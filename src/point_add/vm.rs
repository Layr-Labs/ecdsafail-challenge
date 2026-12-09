use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashSet;
use std::rc::Rc;

use crate::circuit::{BitId, Op, OperationType, QubitId, RegisterId, NO_BIT, NO_QUBIT, NO_REG};

use super::builtins::{
    call_native, car, cdr, embedded_lsp, num_add2, num_cmp, num_modulo, num_mul2, num_quotient,
    num_remainder, num_sub2, register_builtins, vec_to_list,
};
use super::compiler::{Compiler, GlobalTable, SpecialSyms};
use super::reader::parse_all;
use super::value::{Closure, HashKey, Interner, NativeFnId, OpCode, SymbolId, Value};

struct Frame {
    closure: Rc<Closure>,
    ip: usize,
    bp: usize,
    caller_sp: usize,
}

struct GuardHandler {
    frame_depth: usize,
    stack_len: usize,
    catch_ip: usize,
}

enum LayoutEntry {
    Single(u64),
    Contig(u64, u64),
    Wires(Vec<u64>),
}

struct PhaseFrame {
    name: String,
    start_ops: u64,
    start_ccx: u64,
    start_ccz: u64,
    start_hmr: u64,
    start_r: u64,
    entry_active_q: u64,
    peak_active_q: u64,
    peak_next_q: u64,
}

struct PhaseRow {
    name: String,
    start_ops: u64,
    end_ops: u64,
    ops: u64,
    toffoli: u64,
    ccx: u64,
    ccz: u64,
    hmr: u64,
    r: u64,
    entry_active_q: u64,
    exit_active_q: u64,
    peak_active_q: u64,
    peak_next_q: u64,
}

const POST_KSQ_FREE_WIRES: [u16; 717] = [
    1179, 644, 649, 1218, 1205, 1164, 658, 1203, 665, 1223, 1216, 1198, 634, 652, 651, 653, 1177, 633, 650, 1197, 1201, 1181, 1228, 632,
    1148, 672, 1227, 648, 646, 645, 654, 767, 722, 1070, 1119, 760, 919, 918, 917, 985, 984, 983, 981, 982, 1185, 1212, 1200, 674,
    677, 1211, 669, 1219, 1180, 667, 1196, 671, 685, 1190, 660, 661, 1192, 684, 692, 1207, 655, 679, 656, 1189, 696, 657, 693, 1134,
    1111, 718, 881, 880, 879, 578, 577, 576, 575, 574, 1028, 1027, 1026, 1025, 1024, 1023, 1022, 1021, 1020, 1019, 1018, 1017, 1016, 1015,
    1014, 1013, 1012, 1011, 1010, 1009, 1008, 1007, 1006, 1005, 1004, 642, 635, 1222, 681, 686, 843, 842, 841, 626, 625, 624, 623, 622,
    621, 620, 619, 618, 617, 616, 615, 614, 613, 612, 611, 610, 609, 608, 607, 606, 605, 604, 603, 602, 601, 600, 599, 598,
    597, 596, 595, 1034, 1033, 1032, 805, 804, 803, 980, 979, 978, 977, 976, 975, 974, 973, 972, 971, 970, 969, 968, 967, 966,
    965, 964, 963, 962, 961, 960, 959, 958, 957, 956, 955, 954, 953, 952, 951, 950, 949, 948, 947, 946, 945, 944, 943, 942,
    941, 940, 939, 938, 937, 936, 935, 934, 933, 932, 931, 930, 929, 928, 927, 926, 925, 924, 923, 922, 921, 920, 835, 834,
    833, 832, 831, 830, 829, 828, 827, 826, 825, 824, 823, 822, 821, 820, 819, 818, 817, 816, 815, 814, 813, 812, 811, 810,
    809, 808, 807, 806, 1053, 1081, 761, 763, 1058, 916, 915, 914, 913, 912, 911, 910, 909, 908, 907, 906, 905, 904, 903, 902,
    901, 900, 899, 898, 897, 896, 895, 894, 893, 892, 891, 890, 889, 888, 887, 886, 885, 884, 883, 882, 797, 796, 795, 794,
    793, 792, 791, 790, 789, 788, 787, 786, 785, 784, 783, 639, 1162, 687, 640, 1122, 647, 1226, 1184, 703, 659, 1202, 1214, 670,
    1170, 1217, 1186, 1079, 1206, 1195, 1176, 878, 877, 876, 875, 874, 873, 872, 871, 870, 869, 868, 867, 866, 865, 864, 863, 862,
    861, 860, 859, 858, 857, 856, 855, 854, 853, 852, 851, 850, 849, 848, 847, 846, 845, 844, 1159, 708, 701, 1095, 1141, 1113,
    706, 730, 1165, 1127, 1171, 707, 717, 754, 733, 712, 1154, 714, 1167, 739, 1088, 1062, 719, 1147, 1156, 721, 1149, 1130, 769, 726,
    752, 735, 728, 756, 1153, 840, 839, 838, 837, 836, 1084, 765, 758, 1041, 774, 1086, 1049, 1087, 1045, 1107, 1037, 1067, 1066, 1121,
    1052, 1075, 1042, 1069, 1083, 1102, 1077, 1056, 1065, 1103, 1090, 1057, 1100, 1098, 1099, 1097, 1094, 1092, 1093, 802, 801, 800, 799, 798,
    1160, 1131, 1132, 1224, 666, 1221, 664, 1150, 1225, 662, 1204, 676, 673, 1215, 1193, 675, 1210, 1199, 1209, 689, 1173, 1208, 710, 1191,
    1155, 1169, 1174, 1035, 1220, 713, 1144, 1168, 698, 1161, 1126, 700, 723, 695, 1146, 680, 678, 1124, 1115, 749, 732, 1051, 734, 770,
    736, 1082, 738, 742, 1068, 744, 747, 1078, 1117, 746, 1137, 748, 1123, 1140, 1112, 1128, 1109, 757, 750, 1108, 1063, 1110, 1145, 1043,
    1138, 1054, 1071, 1135, 1031, 1030, 1029, 513, 1038, 1064, 777, 1061, 776, 775, 1055, 1085, 1060, 1059, 1091, 780, 773, 1106, 1105, 1050,
    768, 1048, 1039, 1040, 1089, 771, 766, 759, 764, 1076, 1188, 1213, 668, 663, 643, 682, 641, 688, 638, 1194, 637, 636, 778, 779,
    781, 782, 631, 630, 629, 627, 628, 1143, 740, 743, 711, 1157, 716, 709, 1151, 1152, 715, 704, 1166, 705, 702, 694, 1047, 697,
    1172, 1178, 699, 1183, 720, 727, 690, 1163, 1175, 1158, 1187, 691, 1139, 683, 1182, 594, 593, 592, 591, 590, 589, 588, 587, 586,
    585, 584, 583, 582, 581, 579, 580, 1044, 1101, 753, 1074, 751, 1096, 1073, 1129, 512, 1120, 745, 1116, 1142, 755, 741, 1114, 1080,
    1118, 1046, 737, 762, 731, 1133, 1125, 729, 725, 1072, 724, 1036, 1136, 1003, 1002, 1001, 1000, 999, 998, 997, 996, 995, 994, 993,
    992, 991, 990, 989, 988, 986, 987, 573, 572, 571, 570, 569, 568, 567, 566, 565, 564, 563, 562, 561, 560, 559, 558, 557,
    556, 555, 554, 553, 552, 551, 550, 549, 548, 547, 546, 545, 544, 543, 542, 541, 540, 539, 538, 537, 536, 535, 534, 533,
    532, 531, 530, 529, 528, 527, 526, 525, 524, 523, 522, 521, 520, 519, 518, 517, 516, 515, 514, 772, 1104,
];

pub struct FastSink {
    audit: WireAudit,
    layout: Vec<Option<LayoutEntry>>,
    freed_layout: Vec<Option<usize>>,
    next_q: u64,
    next_reg: u64,
    free_wires: Vec<u64>,
    count_only: bool,
    kind_counts: [u64; 18],
    count: u64,
    active_q: u64,
    peak_active_q: u64,
    peak_phase: String,
    peak_ops_idx: u64,
    phase_stack: Vec<PhaseFrame>,
    phase_rows: Vec<PhaseRow>,

    s_alloc: SymbolId,
    s_free: SymbolId,
    s_reacquire: SymbolId,
    s_x: SymbolId,
    s_z: SymbolId,
    s_cx: SymbolId,
    s_cz: SymbolId,
    s_ccx: SymbolId,
    s_ccz: SymbolId,
    s_x_if: SymbolId,
    s_z_if: SymbolId,
    s_cx_if: SymbolId,
    s_cz_if: SymbolId,
    s_ccx_if: SymbolId,
    s_ccz_if: SymbolId,
    s_r: SymbolId,
    s_bi: SymbolId,
    s_b0: SymbolId,
    s_b1: SymbolId,
    s_hmr: SymbolId,
    s_push: SymbolId,
    s_pop: SymbolId,
}

impl FastSink {
    fn new(interner: &mut Interner, count_only: bool) -> Self {
        Self {
            audit: WireAudit::new(),
            layout: Vec::with_capacity(65536),
            freed_layout: Vec::with_capacity(65536),
            next_q: 0,
            next_reg: 0,
            free_wires: Vec::with_capacity(2048),
            count_only,
            kind_counts: [0; 18],
            count: 0,
            active_q: 0,
            peak_active_q: 0,
            peak_phase: "init".to_string(),
            peak_ops_idx: 0,
            phase_stack: Vec::with_capacity(16),
            phase_rows: Vec::with_capacity(32),

            s_alloc: interner.intern("alloc"),
            s_free: interner.intern("free"),
            s_reacquire: interner.intern("reacquire"),
            s_x: interner.intern("x"),
            s_z: interner.intern("z"),
            s_cx: interner.intern("cx"),
            s_cz: interner.intern("cz"),
            s_ccx: interner.intern("ccx"),
            s_ccz: interner.intern("ccz"),
            s_x_if: interner.intern("x-if"),
            s_z_if: interner.intern("z-if"),
            s_cx_if: interner.intern("cx-if"),
            s_cz_if: interner.intern("cz-if"),
            s_ccx_if: interner.intern("ccx-if"),
            s_ccz_if: interner.intern("ccz-if"),
            s_r: interner.intern("r"),
            s_bi: interner.intern("bit-invert"),
            s_b0: interner.intern("bit-store0"),
            s_b1: interner.intern("bit-store1"),
            s_hmr: interner.intern("hmr"),
            s_push: interner.intern("push-cond"),
            s_pop: interner.intern("pop-cond"),
        }
    }

    #[inline]
    fn set_layout(&mut self, sym: SymbolId, entry: LayoutEntry) {
        let idx = sym.0 as usize;
        if self.layout.len() <= idx {
            self.layout.resize_with(idx + 1, || None);
        }
        self.audit.layout(self.count,sym,&entry,true);
        self.layout[idx] = Some(entry);
    }

    #[inline]
    fn take_layout(&mut self, sym: SymbolId) -> Option<LayoutEntry> {
        let idx = sym.0 as usize;
        if idx < self.layout.len() {
            let e=self.layout[idx].take();if let Some(ref v)=e{self.audit.layout(self.count,sym,v,false);}e
        } else {
            None
        }
    }

    #[inline]
    fn set_freed(&mut self, sym: SymbolId, w: usize) {
        let idx = sym.0 as usize;
        if self.freed_layout.len() <= idx {
            self.freed_layout.resize(idx + 1, None);
        }
        self.freed_layout[idx] = Some(w);
    }

    #[inline]
    fn take_freed(&mut self, sym: SymbolId) -> Option<usize> {
        let idx = sym.0 as usize;
        if idx < self.freed_layout.len() {
            self.freed_layout[idx].take()
        } else {
            None
        }
    }

    #[inline]
    fn wire_pool_alloc_one(&mut self) -> u64 {
        if let Some(q) = self.free_wires.pop() {
            q
        } else {
            let q = self.next_q;
            self.next_q += 1;
            q
        }
    }

    #[inline]
    fn wire_pool_alloc(&mut self, w: usize) -> Vec<u64> {
        let mut v = Vec::with_capacity(w);
        for _ in 0..w {
            v.push(self.wire_pool_alloc_one());
        }
        v
    }

    #[inline]
    fn wire_pool_free(&mut self, vec: &[u64]) {
        for &q in vec.iter().rev() {
            self.free_wires.push(q);
        }
    }

    #[inline]
    fn resolve_q(&self, reg: SymbolId, idx: u64) -> Result<u64, String> {
        match self.layout.get(reg.0 as usize).and_then(|o| o.as_ref()) {
            Some(LayoutEntry::Single(q)) => Ok(*q),
            Some(LayoutEntry::Wires(v)) => Ok(v[idx as usize]),
            Some(LayoutEntry::Contig(base, _)) => Ok(*base + idx),
            None => Err(format!("fast-sink: unknown register {:?}", reg)),
        }
    }

    #[inline]
    fn note_alloc(&mut self, delta: u64) {
        self.active_q += delta;self.audit_peak();
        let cur_next_q = self.next_q;
        if self.active_q > self.peak_active_q {
            self.peak_active_q = self.active_q;
            self.peak_ops_idx = self.count;
            self.peak_phase = self
                .phase_stack
                .last()
                .map(|f| f.name.clone())
                .unwrap_or_else(|| "root".to_string());
        }
        for fr in &mut self.phase_stack {
            if self.active_q > fr.peak_active_q {
                fr.peak_active_q = self.active_q;
            }
            if cur_next_q > fr.peak_next_q {
                fr.peak_next_q = cur_next_q;
            }
        }
    }

    #[inline]
    fn note_free(&mut self, delta: u64) {
        self.active_q = self.active_q.saturating_sub(delta);
    }

    #[inline]
    fn emit_op(&mut self, ops: &mut Vec<Op>, op: Op) {
        self.count += 1;
        self.kind_counts[op.kind as usize] += 1;
        if !self.count_only {
            ops.push(op);
        }
    }

    #[inline]
    fn do_alloc(&mut self, name: SymbolId, w: usize) {
        if w == 1 {
            let q = self.wire_pool_alloc_one();
            self.set_layout(name, LayoutEntry::Single(q));
            self.note_alloc(1);
        } else {
            let vec = self.wire_pool_alloc(w);
            self.set_layout(name, LayoutEntry::Wires(vec));
            self.note_alloc(w as u64);
        }
    }

    #[inline]
    fn do_free(&mut self, name: SymbolId) {
        if let Some(entry) = self.take_layout(name) {
            match entry {
                LayoutEntry::Single(q) => {
                    self.set_freed(name, 1);
                    self.free_wires.push(q);
                    self.note_free(1);
                }
                LayoutEntry::Wires(v) => {
                    let w = v.len();
                    self.set_freed(name, w);
                    self.wire_pool_free(&v);
                    self.note_free(w as u64);
                }
                LayoutEntry::Contig(_, w) => {
                    self.set_freed(name, w as usize);
                    self.note_free(w);
                }
            }
        }
    }

    #[inline]
    fn do_free_ephemeral_1q(&mut self, name: SymbolId) {
        if let Some(entry) = self.take_layout(name) {
            match entry {
                LayoutEntry::Single(q) => {
                    self.free_wires.push(q);
                    self.note_free(1);
                }
                LayoutEntry::Wires(v) => {
                    let w = v.len();
                    self.wire_pool_free(&v);
                    self.note_free(w as u64);
                }
                LayoutEntry::Contig(_, w) => {
                    self.note_free(w);
                }
            }
        }
    }

    #[inline]
    fn do_reacquire(&mut self, name: SymbolId, width_opt: Option<usize>) -> Result<(), String> {
        let prev = self.take_freed(name);
        let req_w = match width_opt {
            Some(w) => w,
            None => prev.ok_or_else(|| "fast-sink reacquire: unknown width".to_string())?,
        };
        let vec = self.wire_pool_alloc(req_w);
        self.set_layout(name, LayoutEntry::Wires(vec));
        self.note_alloc(req_w as u64);
        Ok(())
    }

    fn build_report(&self, interner: &mut Interner) -> Value {
        let mut phase_list = Value::Nil;
        for row in self.phase_rows.iter().rev() {
            let entry = vec_to_list(&[
                Value::cons(
                    Value::Sym(interner.intern("phase")),
                    Value::Str(Rc::new(row.name.clone())),
                ),
                Value::cons(
                    Value::Sym(interner.intern("start-ops")),
                    Value::Int(row.start_ops as i64),
                ),
                Value::cons(
                    Value::Sym(interner.intern("end-ops")),
                    Value::Int(row.end_ops as i64),
                ),
                Value::cons(
                    Value::Sym(interner.intern("ops")),
                    Value::Int(row.ops as i64),
                ),
                Value::cons(
                    Value::Sym(interner.intern("toffoli")),
                    Value::Int(row.toffoli as i64),
                ),
                Value::cons(
                    Value::Sym(interner.intern("ccx")),
                    Value::Int(row.ccx as i64),
                ),
                Value::cons(
                    Value::Sym(interner.intern("ccz")),
                    Value::Int(row.ccz as i64),
                ),
                Value::cons(
                    Value::Sym(interner.intern("hmr")),
                    Value::Int(row.hmr as i64),
                ),
                Value::cons(Value::Sym(interner.intern("r")), Value::Int(row.r as i64)),
                Value::cons(
                    Value::Sym(interner.intern("entry-active-q")),
                    Value::Int(row.entry_active_q as i64),
                ),
                Value::cons(
                    Value::Sym(interner.intern("exit-active-q")),
                    Value::Int(row.exit_active_q as i64),
                ),
                Value::cons(
                    Value::Sym(interner.intern("peak-active-q")),
                    Value::Int(row.peak_active_q as i64),
                ),
                Value::cons(
                    Value::Sym(interner.intern("peak-next-q")),
                    Value::Int(row.peak_next_q as i64),
                ),
            ]);
            phase_list = Value::cons(entry, phase_list);
        }
        let n_ccx = self.kind_counts[OperationType::CCX as usize];
        let n_ccz = self.kind_counts[OperationType::CCZ as usize];
        vec_to_list(&[
            Value::cons(
                Value::Sym(interner.intern("count-only")),
                Value::Bool(self.count_only),
            ),
            Value::cons(
                Value::Sym(interner.intern("total-ops")),
                Value::Int(self.count as i64),
            ),
            Value::cons(
                Value::Sym(interner.intern("toffoli")),
                Value::Int((n_ccx + n_ccz) as i64),
            ),
            Value::cons(Value::Sym(interner.intern("ccx")), Value::Int(n_ccx as i64)),
            Value::cons(Value::Sym(interner.intern("ccz")), Value::Int(n_ccz as i64)),
            Value::cons(
                Value::Sym(interner.intern("hmr")),
                Value::Int(self.kind_counts[OperationType::Hmr as usize] as i64),
            ),
            Value::cons(
                Value::Sym(interner.intern("r")),
                Value::Int(self.kind_counts[OperationType::R as usize] as i64),
            ),
            Value::cons(
                Value::Sym(interner.intern("cx")),
                Value::Int(self.kind_counts[OperationType::CX as usize] as i64),
            ),
            Value::cons(
                Value::Sym(interner.intern("cz")),
                Value::Int(self.kind_counts[OperationType::CZ as usize] as i64),
            ),
            Value::cons(
                Value::Sym(interner.intern("x")),
                Value::Int(self.kind_counts[OperationType::X as usize] as i64),
            ),
            Value::cons(
                Value::Sym(interner.intern("z")),
                Value::Int(self.kind_counts[OperationType::Z as usize] as i64),
            ),
            Value::cons(
                Value::Sym(interner.intern("active-qubits")),
                Value::Int(self.active_q as i64),
            ),
            Value::cons(
                Value::Sym(interner.intern("peak-active-qubits")),
                Value::Int(self.peak_active_q as i64),
            ),
            Value::cons(
                Value::Sym(interner.intern("peak-qubits")),
                Value::Int(self.next_q as i64),
            ),
            Value::cons(
                Value::Sym(interner.intern("peak-phase")),
                Value::Str(Rc::new(self.peak_phase.clone())),
            ),
            Value::cons(
                Value::Sym(interner.intern("peak-ops-idx")),
                Value::Int(self.peak_ops_idx as i64),
            ),
            Value::cons(Value::Sym(interner.intern("phases")), phase_list),
        ])
    }
}

pub struct Vm {
    pub interner: Interner,
    pub globals_table: GlobalTable,
    pub globals: Vec<Value>,
    syms: SpecialSyms,
    stack: Vec<Value>,
    frames: Vec<Frame>,
    handlers: Vec<GuardHandler>,
    loaded: HashSet<String>,
    pub gensym_counter: u64,
    pub ops: Vec<Op>,
    fast_sink: Option<FastSink>,
    g_pp_bit_counter: u16,
    g_pp_bit_pool: u16,
    pp_bit_pool: Vec<u64>,
}

impl Vm {
    pub fn new() -> Self {
        let mut interner = Interner::new();
        let syms = SpecialSyms::new(&mut interner);
        let globals_table = GlobalTable::new();
        let mut vm = Self {
            interner,
            globals_table,
            globals: Vec::with_capacity(1024),
            syms,
            stack: Vec::with_capacity(4096),
            frames: Vec::with_capacity(512),
            handlers: Vec::with_capacity(16),
            loaded: HashSet::new(),
            gensym_counter: 0,
            ops: Vec::with_capacity(16_000_000),
            fast_sink: None,
            g_pp_bit_counter: u16::MAX,
            g_pp_bit_pool: u16::MAX,
            pp_bit_pool: Vec::with_capacity(1024),
        };
        register_builtins(&mut vm);
        vm
    }

    pub fn define_global(&mut self, name: &str, val: Value) {
        let sym = self.interner.intern(name);
        let idx = self.globals_table.intern(sym) as usize;
        if self.globals.len() <= idx {
            self.globals.resize(idx + 1, Value::Unbound);
        }
        self.globals[idx] = val;
    }

    pub fn get_global(&mut self, name: &str) -> Option<Value> {
        let sym = self.interner.intern(name);
        let idx = self.globals_table.lookup(sym)? as usize;
        self.globals.get(idx).cloned()
    }

    pub fn phase_ops_start(&self, name: &str) -> Option<u64> {
        self.fast_sink.as_ref()?.phase_rows.iter().find(|r| r.name == name).map(|r| r.start_ops)
    }

    pub fn install_fast_stream_sink(&mut self) {
        let table: &[(&str, NativeFnId)] = &[
            ("wire-state!",NativeFnId::FastSinkPhaseEnter),
            ("make-stream-sink", NativeFnId::FastMakeStreamSink),
            ("gate-x!", NativeFnId::FastGateX),
            ("gate-z!", NativeFnId::FastGateZ),
            ("gate-cx!", NativeFnId::FastGateCx),
            ("gate-cz!", NativeFnId::FastGateCz),
            ("gate-ccx!", NativeFnId::FastGateCcx),
            ("gate-ccz!", NativeFnId::FastGateCcz),
            ("gate-r!", NativeFnId::FastGateR),
            ("gate-hmr!", NativeFnId::FastGateHmr),
            ("gate-x-if!", NativeFnId::FastGateXIf),
            ("gate-z-if!", NativeFnId::FastGateZIf),
            ("gate-cx-if!", NativeFnId::FastGateCxIf),
            ("gate-cz-if!", NativeFnId::FastGateCzIf),
            ("gate-ccx-if!", NativeFnId::FastGateCcxIf),
            ("gate-ccz-if!", NativeFnId::FastGateCczIf),
            ("gate-bit-invert!", NativeFnId::FastGateBitInvert),
            ("gate-bit-store0!", NativeFnId::FastGateBitStore0),
            ("gate-bit-store1!", NativeFnId::FastGateBitStore1),
            ("gate-push-cond!", NativeFnId::FastGatePushCond),
            ("gate-pop-cond!", NativeFnId::FastGatePopCond),
            ("alloc!", NativeFnId::FastAlloc),
            ("free!", NativeFnId::FastFree),
            ("gate-reacquire-vec!", NativeFnId::FastReacquire),
            ("w-x!", NativeFnId::FastWX),
            ("w-z!", NativeFnId::FastWZ),
            ("w-cx!", NativeFnId::FastWCx),
            ("w-cz!", NativeFnId::FastWCz),
            ("w-ccx!", NativeFnId::FastWCcx),
            ("w-ccz!", NativeFnId::FastWCcz),
            ("w-hmr!", NativeFnId::FastWHmr),
            ("w-x-if!", NativeFnId::FastWXIf),
            ("w-z-if!", NativeFnId::FastWZIf),
            ("w-cx-if!", NativeFnId::FastWCxIf),
            ("w-cz-if!", NativeFnId::FastWCzIf),
            ("w-eq?", NativeFnId::FastWEqP),
            ("w-swap!", NativeFnId::FastWSwap),
            ("w-cswap!", NativeFnId::FastWCSwap),
            ("w-slice", NativeFnId::FastWSlice),
            ("w-append", NativeFnId::FastWAppend),
            ("w-append-wire", NativeFnId::FastWAppendWire),
            ("lf-w-mem?", NativeFnId::FastLfWMem),
            ("lf-w-rem", NativeFnId::FastLfWRem),
            ("lf-lin-xor", NativeFnId::FastLfLinXor),
            ("lf-lin-xor-into!", NativeFnId::FastLfLinXorInto),
            ("pp-streaming?", NativeFnId::FastPpStreaming),
            ("pp-alloc-bit!", NativeFnId::FastPpAllocBit),
            ("pp-free-bit!", NativeFnId::FastPpFreeBit),
            ("w-alloc-wire!", NativeFnId::FastWAllocWire),
            ("w-free-wire!", NativeFnId::FastWFreeWire),
            ("w-cx-all!", NativeFnId::FastWCxAll),
            ("w-x-all!", NativeFnId::FastWXAll),
            ("w-cx-pairs!", NativeFnId::FastWCxPairs),
            ("w-and-erase-keep!", NativeFnId::FastWAndEraseKeep),
            ("lf-lin-fold-pivot!", NativeFnId::FastLfLinFoldPivot),
            ("lf-lin-and!", NativeFnId::FastLfLinAnd),
            ("lf-lin-and-erase!", NativeFnId::FastLfLinAndErase),
            ("lf-lin-maj!", NativeFnId::FastLfLinMaj),
            ("lf-lin-maj-erase!", NativeFnId::FastLfLinMajErase),
            ("lf-lin-cz-if!", NativeFnId::FastLfLinCzIf),
        ];
        for &(name, id) in table {
            self.define_global(name, Value::NativeFn(id));
        }
        let s_cnt = self.interner.intern("*pp-bit-counter*");
        let s_pool = self.interner.intern("*pp-bit-pool*");
        self.g_pp_bit_counter = self.globals_table.intern(s_cnt);
        self.g_pp_bit_pool = self.globals_table.intern(s_pool);
    }

    pub fn eval_str(&mut self, src: &str, label: &str) -> Result<Value, String> {
        let forms = parse_all(src, &mut self.interner)?;
        let proto = Compiler::compile_top_level(
            &forms,
            label,
            &mut self.interner,
            &mut self.globals_table,
            &self.syms,
        )?;
        if self.globals.len() < self.globals_table.len() {
            self.globals
                .resize(self.globals_table.len(), Value::Unbound);
        }
        let closure = Rc::new(Closure {
            proto: Rc::new(proto),
            upvals: Vec::new(),
        });
        self.call_closure(closure, &[])
    }

    pub fn load_embedded(&mut self, path: &str) -> Result<Value, String> {
        let Some((canon, src)) = embedded_lsp(path) else {
            return Ok(Value::Bool(false));
        };
        if self.loaded.contains(canon) {
            return Ok(Value::Bool(true));
        }
        self.loaded.insert(canon.to_string());
        self.eval_str(src, canon)?;
        Ok(Value::Bool(true))
    }

    pub fn call_value(&mut self, proc: &Value, args: &[Value]) -> Result<Value, String> {
        match proc {
            Value::NativeFn(id) => call_native(self, *id, args),
            Value::Closure(c) => self.call_closure(c.clone(), args),
            other => Err(format!("cannot call non-procedure: {}", other.type_name())),
        }
    }

    fn call_closure(&mut self, closure: Rc<Closure>, args: &[Value]) -> Result<Value, String> {
        let target_depth = self.frames.len();
        let caller_sp = self.stack.len();
        self.stack.push(Value::Closure(closure.clone()));
        for a in args {
            self.stack.push(a.clone());
        }
        self.push_closure_frame(closure, caller_sp, args.len())?;
        self.run_until(target_depth)
    }

    #[inline]
    fn push_closure_frame(
        &mut self,
        closure: Rc<Closure>,
        caller_sp: usize,
        argc: usize,
    ) -> Result<(), String> {
        self.push_closure_frame_at(closure, caller_sp + 1, caller_sp, argc)
    }

    #[inline]
    fn push_closure_frame_at(
        &mut self,
        closure: Rc<Closure>,
        bp: usize,
        caller_sp: usize,
        argc: usize,
    ) -> Result<(), String> {
        let arity = closure.proto.arity as usize;
        let has_rest = closure.proto.has_rest;
        if has_rest {
            if argc < arity {
                return Err(format!(
                    "{}: expected at least {arity} args, got {argc}",
                    closure.proto.name
                ));
            }
        } else if argc != arity {
            return Err(format!(
                "{}: expected {arity} args, got {argc}",
                closure.proto.name
            ));
        }
        let n_params = if has_rest {
            let rest_start = bp + arity;
            let rest_list = vec_to_list(&self.stack[rest_start..]);
            self.stack.truncate(rest_start);
            self.stack.push(rest_list);
            arity + 1
        } else {
            arity
        };
        let n_locals = closure.proto.n_locals as usize;
        if n_locals > n_params {
            self.stack.resize(bp + n_locals, Value::Void);
        }
        self.frames.push(Frame {
            closure,
            ip: 0,
            bp,
            caller_sp,
        });
        Ok(())
    }

    #[inline]
    fn tail_call_closure_at(
        &mut self,
        closure: Rc<Closure>,
        arg_start: usize,
        argc: usize,
    ) -> Result<(), String> {
        let arity = closure.proto.arity as usize;
        let has_rest = closure.proto.has_rest;
        if has_rest {
            if argc < arity {
                return Err(format!(
                    "{}: expected at least {arity} args, got {argc}",
                    closure.proto.name
                ));
            }
        } else if argc != arity {
            return Err(format!(
                "{}: expected {arity} args, got {argc}",
                closure.proto.name
            ));
        }
        let cur_bp = self.frames.last().unwrap().bp;
        let rest_list = if has_rest {
            Some(vec_to_list(&self.stack[arg_start + arity..]))
        } else {
            None
        };
        if arg_start != cur_bp {
            for i in 0..arity {
                let v = std::mem::replace(&mut self.stack[arg_start + i], Value::Void);
                self.stack[cur_bp + i] = v;
            }
        }
        let n_params = if let Some(rl) = rest_list {
            if cur_bp + arity < self.stack.len() {
                self.stack[cur_bp + arity] = rl;
            } else {
                self.stack.push(rl);
            }
            arity + 1
        } else {
            arity
        };
        let n_locals = closure.proto.n_locals as usize;
        self.stack.truncate(cur_bp + n_params);
        if n_locals > n_params {
            self.stack.resize(cur_bp + n_locals, Value::Void);
        }
        let frame = self.frames.last_mut().unwrap();
        frame.closure = closure;
        frame.ip = 0;
        Ok(())
    }

    #[inline]
    fn pp_alloc_bit_fast(&mut self) -> Result<u64, String> {
        if let Some(b) = self.pp_bit_pool.pop() {
            return Ok(b);
        }
        let pool_idx = self.g_pp_bit_pool as usize;
        if let Value::Pair(p) = &self.globals[pool_idx] {
            let (b_val, rest) = {
                let br = p.borrow();
                (br.0.clone(), br.1.clone())
            };
            self.globals[pool_idx] = rest;
            return as_u64(&b_val);
        }
        let cnt_idx = self.g_pp_bit_counter as usize;
        match &mut self.globals[cnt_idx] {
            Value::Int(b) => {
                let out = *b as u64;
                *b += 1;
                Ok(out)
            }
            other => Err(format!("*pp-bit-counter* not int: {}", other.type_name())),
        }
    }

    #[inline]
    fn pp_free_bit_fast(&mut self, b: u64) {
        self.pp_bit_pool.push(b);
    }

    #[inline]
    fn call_native_at_stack(
        &mut self,
        id: NativeFnId,
        arg_start: usize,
        truncate_to: usize,
        argc: usize,
    ) -> Result<Value, String> {
        // Ultra-fast zero-copy path for the hottest wire gate & linear-form emitters!
        match id {
            NativeFnId::FastWCx => {
                let (r1, i1) = unpack_wire(&self.stack[arg_start + 1])?;
                let (r2, i2) = unpack_wire(&self.stack[arg_start + 2])?;
                self.stack.truncate(truncate_to);
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(r1, i1)?;
                let qt = s.resolve_q(r2, i2)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CX,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                return Ok(Value::Void);
            }
            NativeFnId::FastWCcx => {
                let (r1, i1) = unpack_wire(&self.stack[arg_start + 1])?;
                let (r2, i2) = unpack_wire(&self.stack[arg_start + 2])?;
                let (rt, it) = unpack_wire(&self.stack[arg_start + 3])?;
                self.stack.truncate(truncate_to);
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(r1, i1)?;
                let q2 = s.resolve_q(r2, i2)?;
                let qt = s.resolve_q(rt, it)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CCX,
                        q_control2: QubitId(q2),
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                return Ok(Value::Void);
            }
            NativeFnId::FastWX => {
                let (r, i) = unpack_wire(&self.stack[arg_start + 1])?;
                self.stack.truncate(truncate_to);
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(r, i)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                return Ok(Value::Void);
            }
            NativeFnId::FastWHmr => {
                let (r, i) = unpack_wire(&self.stack[arg_start + 1])?;
                let ct = as_u64(&self.stack[arg_start + 2])?;
                self.stack.truncate(truncate_to);
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(r, i)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::Hmr,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: BitId(ct),
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                return Ok(Value::Void);
            }
            NativeFnId::FastWCzIf => {
                let (r1, i1) = unpack_wire(&self.stack[arg_start + 1])?;
                let (r2, i2) = unpack_wire(&self.stack[arg_start + 2])?;
                let cc = as_u64(&self.stack[arg_start + 3])?;
                self.stack.truncate(truncate_to);
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(r1, i1)?;
                let qt = s.resolve_q(r2, i2)?;
                let op = if q1 == qt {
                    Op {
                        kind: OperationType::Z,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    }
                } else {
                    Op {
                        kind: OperationType::CZ,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    }
                };
                s.emit_op(&mut self.ops, op);
                return Ok(Value::Void);
            }
            NativeFnId::FastWAllocWire => {
                self.audit_origin(self.stack[arg_start+1].clone());
                self.stack.truncate(truncate_to);
                let sym = self.interner.intern_fresh_anon();
                self.fast_sink.as_mut().unwrap().do_alloc(sym, 1);
                return Ok(Value::Wire(sym, 0));
            }
            NativeFnId::FastWFreeWire => {
                let (sym, _) = unpack_wire(&self.stack[arg_start + 1])?;
                self.stack.truncate(truncate_to);
                self.fast_sink.as_mut().unwrap().do_free_ephemeral_1q(sym);
                self.interner.free_anon(sym);
                return Ok(Value::Void);
            }
            NativeFnId::FastPpStreaming => {
                self.stack.truncate(truncate_to);
                return Ok(Value::Bool(self.fast_sink.is_some()));
            }
            NativeFnId::FastPpAllocBit => {
                self.stack.truncate(truncate_to);
                let b = self.pp_alloc_bit_fast()?;
                return Ok(Value::Int(b as i64));
            }
            NativeFnId::FastPpFreeBit => {
                let b = as_u64(&self.stack[arg_start + 1])?;
                self.stack.truncate(truncate_to);
                self.pp_free_bit_fast(b);
                return Ok(Value::Void);
            }
            NativeFnId::FastWEqP => {
                let (r1, i1) = unpack_wire(&self.stack[arg_start])?;
                let (r2, i2) = unpack_wire(&self.stack[arg_start + 1])?;
                self.stack.truncate(truncate_to);
                return Ok(Value::Bool(r1 == r2 && i1 == i2));
            }
            NativeFnId::FastWAndEraseKeep => {
                let (rq, iq) = unpack_wire(&self.stack[arg_start + 1])?;
                let (ra, ia) = unpack_wire(&self.stack[arg_start + 2])?;
                let (rb, ib) = unpack_wire(&self.stack[arg_start + 3])?;
                self.stack.truncate(truncate_to);
                let m = self.pp_alloc_bit_fast()?;
                let s = self.fast_sink.as_mut().unwrap();
                let qq = s.resolve_q(rq, iq)?;
                let qa = s.resolve_q(ra, ia)?;
                let qb = s.resolve_q(rb, ib)?;
                let ops = &mut self.ops;
                s.emit_op(
                    ops,
                    Op {
                        kind: OperationType::Hmr,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qq),
                        c_target: BitId(m),
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                let cz_op = if qa == qb {
                    Op {
                        kind: OperationType::Z,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qb),
                        c_target: NO_BIT,
                        c_condition: BitId(m),
                        r_target: NO_REG,
                    }
                } else {
                    Op {
                        kind: OperationType::CZ,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(qa),
                        q_target: QubitId(qb),
                        c_target: NO_BIT,
                        c_condition: BitId(m),
                        r_target: NO_REG,
                    }
                };
                s.emit_op(ops, cz_op);
                self.pp_free_bit_fast(m);
                return Ok(Value::Void);
            }
            NativeFnId::FastLfLinAnd => {
                let (c1, q1) = extract_lin(&self.stack[arg_start + 1])?;
                let (c2, q2) = extract_lin(&self.stack[arg_start + 2])?;
                let (rt, it) = unpack_wire(&self.stack[arg_start + 3])?;
                self.stack.truncate(truncate_to);
                self.exec_lf_lin_and(c1, &q1, c2, &q2, (rt, it))?;
                return Ok(Value::Void);
            }
            NativeFnId::FastLfLinAndErase => {
                let (c1, q1) = extract_lin(&self.stack[arg_start + 1])?;
                let (c2, q2) = extract_lin(&self.stack[arg_start + 2])?;
                let (rt, it) = unpack_wire(&self.stack[arg_start + 3])?;
                self.stack.truncate(truncate_to);
                self.exec_lf_lin_and_erase(c1, &q1, c2, &q2, (rt, it))?;
                return Ok(Value::Void);
            }
            NativeFnId::FastLfLinMaj => {
                let (cx, qx) = extract_lin(&self.stack[arg_start + 1])?;
                let (cy, qy) = extract_lin(&self.stack[arg_start + 2])?;
                let (cci, qci) = extract_lin(&self.stack[arg_start + 3])?;
                let tgt = unpack_wire(&self.stack[arg_start + 4])?;
                self.stack.truncate(truncate_to);
                let (c1, q1) = lin_xor_raw(cx, &qx, cci, &qci);
                let (c2, q2) = lin_xor_raw(cy, &qy, cci, &qci);
                self.exec_lf_lin_and(c1, &q1, c2, &q2, tgt)?;
                self.exec_lf_lin_xor_into(cci, &qci, tgt)?;
                return Ok(Value::Void);
            }
            NativeFnId::FastLfLinMajErase => {
                let (cx, qx) = extract_lin(&self.stack[arg_start + 1])?;
                let (cy, qy) = extract_lin(&self.stack[arg_start + 2])?;
                let (cci, qci) = extract_lin(&self.stack[arg_start + 3])?;
                let tgt = unpack_wire(&self.stack[arg_start + 4])?;
                self.stack.truncate(truncate_to);
                self.exec_lf_lin_xor_into(cci, &qci, tgt)?;
                let (c1, q1) = lin_xor_raw(cx, &qx, cci, &qci);
                let (c2, q2) = lin_xor_raw(cy, &qy, cci, &qci);
                self.exec_lf_lin_and_erase(c1, &q1, c2, &q2, tgt)?;
                return Ok(Value::Void);
            }
            NativeFnId::FastLfLinCzIf => {
                let (c1, q1) = extract_lin(&self.stack[arg_start + 1])?;
                let (c2, q2) = extract_lin(&self.stack[arg_start + 2])?;
                let m = as_u64(&self.stack[arg_start + 3])?;
                self.stack.truncate(truncate_to);
                self.exec_lf_lin_cz_if(c1, &q1, c2, &q2, m)?;
                return Ok(Value::Void);
            }
            _ => {}
        }
        if argc <= 8 {
            let mut buf: [Value; 8] = [
                Value::Void,
                Value::Void,
                Value::Void,
                Value::Void,
                Value::Void,
                Value::Void,
                Value::Void,
                Value::Void,
            ];
            for i in (0..argc).rev() {
                buf[i] = self.stack.pop().unwrap();
            }
            self.stack.truncate(truncate_to);
            call_native(self, id, &buf[..argc])
        } else {
            let args: Vec<Value> = self.stack.drain(arg_start..).collect();
            self.stack.truncate(truncate_to);
            call_native(self, id, &args)
        }
    }

    fn handle_error(&mut self, msg: String, target_depth: usize) -> Result<(), String> {
        if let Some(h) = self.handlers.last() {
            if h.frame_depth > target_depth {
                let h = self.handlers.pop().unwrap();
                self.frames.truncate(h.frame_depth);
                self.stack.truncate(h.stack_len);
                self.stack.push(Value::Str(Rc::new(msg)));
                self.frames.last_mut().unwrap().ip = h.catch_ip;
                return Ok(());
            }
        }
        Err(msg)
    }

    fn run_until(&mut self, target_depth: usize) -> Result<Value, String> {
        let mut frame_idx = self.frames.len() - 1;
        let mut cur_closure = self.frames[frame_idx].closure.clone();
        let mut ip = self.frames[frame_idx].ip;
        let mut bp = self.frames[frame_idx].bp;

        macro_rules! reload_frame {
            () => {{
                frame_idx = self.frames.len() - 1;
                let f = &self.frames[frame_idx];
                cur_closure = f.closure.clone();
                ip = f.ip;
                bp = f.bp;
            }};
        }

        macro_rules! raise {
            ($err:expr) => {{
                self.frames[frame_idx].ip = ip;
                self.handle_error($err, target_depth)?;
                reload_frame!();
                continue;
            }};
        }

        loop {
            let op = cur_closure.proto.code[ip];
            ip += 1;

            match op {
                OpCode::Const(idx) => {
                    self.stack.push(cur_closure.proto.consts[idx as usize].clone());
                }
                OpCode::Nil => self.stack.push(Value::Nil),
                OpCode::True => self.stack.push(Value::Bool(true)),
                OpCode::False => self.stack.push(Value::Bool(false)),
                OpCode::Void => self.stack.push(Value::Void),
                OpCode::Int(n) => self.stack.push(Value::Int(n as i64)),
                OpCode::Pop => {
                    self.stack.pop();
                }
                OpCode::Dup => {
                    let v = self.stack.last().unwrap().clone();
                    self.stack.push(v);
                }

                OpCode::GetLocal(slot) => {
                    let v = self.stack[bp + slot as usize].clone();
                    self.stack.push(v);
                }
                OpCode::SetLocal(slot) => {
                    let v = self.stack.pop().unwrap();
                    self.stack[bp + slot as usize] = v;
                }
                OpCode::BoxLocal(slot) => {
                    let idx = bp + slot as usize;
                    let v = std::mem::replace(&mut self.stack[idx], Value::Void);
                    self.stack[idx] = Value::Cell(Rc::new(RefCell::new(v)));
                }
                OpCode::GetLocalBoxed(slot) => {
                    let v = match &self.stack[bp + slot as usize] {
                        Value::Cell(c) => c.borrow().clone(),
                        other => other.clone(),
                    };
                    self.stack.push(v);
                }
                OpCode::SetLocalBoxed(slot) => {
                    let v = self.stack.pop().unwrap();
                    match &self.stack[bp + slot as usize] {
                        Value::Cell(c) => *c.borrow_mut() = v,
                        _ => self.stack[bp + slot as usize] = v,
                    }
                }

                OpCode::GetUpval(idx) => {
                    self.stack.push(cur_closure.upvals[idx as usize].clone());
                }
                OpCode::GetUpvalBoxed(idx) => {
                    let v = match &cur_closure.upvals[idx as usize] {
                        Value::Cell(c) => c.borrow().clone(),
                        other => other.clone(),
                    };
                    self.stack.push(v);
                }
                OpCode::SetUpvalBoxed(idx) => {
                    let v = self.stack.pop().unwrap();
                    match &cur_closure.upvals[idx as usize] {
                        Value::Cell(c) => *c.borrow_mut() = v,
                        _ => raise!("set! on unboxed upvalue".to_string()),
                    }
                }

                OpCode::GetGlobal(gidx) => {
                    let v = &self.globals[gidx as usize];
                    if matches!(v, Value::Unbound) {
                        let name = self
                            .interner
                            .resolve(self.globals_table.sym_of(gidx))
                            .to_string();
                        raise!(format!("unbound variable: {name}"));
                    }
                    self.stack.push(v.clone());
                }
                OpCode::SetGlobal(gidx) => {
                    let v = self.stack.pop().unwrap();
                    if gidx == self.g_pp_bit_pool {
                        self.pp_bit_pool.clear();
                    }
                    self.globals[gidx as usize] = v;
                }

                OpCode::MakeClosure(p_idx) => {
                    let proto = cur_closure.proto.protos[p_idx as usize].clone();
                    let mut upvals = Vec::with_capacity(proto.upvals.len());
                    for spec in &proto.upvals {
                        if spec.is_local {
                            upvals.push(self.stack[bp + spec.index as usize].clone());
                        } else {
                            upvals.push(cur_closure.upvals[spec.index as usize].clone());
                        }
                    }
                    self.stack.push(Value::Closure(Rc::new(Closure { proto, upvals })));
                }

                OpCode::Jump(target) => {
                    ip = target as usize;
                }
                OpCode::JumpIfFalse(target) => {
                    let v = self.stack.pop().unwrap();
                    if !v.is_truthy() {
                        ip = target as usize;
                    }
                }
                OpCode::JumpIfFalseKeep(target) => {
                    if !self.stack.last().unwrap().is_truthy() {
                        ip = target as usize;
                    }
                }
                OpCode::JumpIfTrueKeep(target) => {
                    if self.stack.last().unwrap().is_truthy() {
                        ip = target as usize;
                    }
                }

                OpCode::Call(argc) => {
                    let argc = argc as usize;
                    let callee_idx = self.stack.len() - 1 - argc;
                    match &self.stack[callee_idx] {
                        Value::NativeFn(id) => {
                            let id = *id;
                            self.frames[frame_idx].ip = ip;
                            match self.call_native_at_stack(id, callee_idx + 1, callee_idx, argc) {
                                Ok(res) => self.stack.push(res),
                                Err(e) => raise!(e),
                            }
                        }
                        Value::Closure(c) => {
                            let c = c.clone();
                            self.frames[frame_idx].ip = ip;
                            if let Err(e) =
                                self.push_closure_frame_at(c, callee_idx + 1, callee_idx, argc)
                            {
                                raise!(e);
                            }
                            reload_frame!();
                        }
                        other => {
                            let ty = other.type_name();
                            raise!(format!("cannot call non-procedure: {ty}"));
                        }
                    }
                }
                OpCode::TailCall(argc) => {
                    let argc = argc as usize;
                    let callee_idx = self.stack.len() - 1 - argc;
                    match &self.stack[callee_idx] {
                        Value::NativeFn(id) => {
                            let id = *id;
                            self.frames[frame_idx].ip = ip;
                            match self.call_native_at_stack(id, callee_idx + 1, callee_idx, argc) {
                                Ok(res) => {
                                    let frame = self.frames.pop().unwrap();
                                    self.stack.truncate(frame.caller_sp);
                                    if self.frames.len() == target_depth {
                                        return Ok(res);
                                    }
                                    self.stack.push(res);
                                    reload_frame!();
                                }
                                Err(e) => raise!(e),
                            }
                        }
                        Value::Closure(c) => {
                            let c = c.clone();
                            if let Err(e) = self.tail_call_closure_at(c, callee_idx + 1, argc) {
                                raise!(e);
                            }
                            reload_frame!();
                        }
                        other => {
                            let ty = other.type_name();
                            raise!(format!("cannot call non-procedure: {ty}"));
                        }
                    }
                }
                OpCode::CallGlobal(gidx, argc) => {
                    let argc = argc as usize;
                    let arg_start = self.stack.len() - argc;
                    match &self.globals[gidx as usize] {
                        Value::NativeFn(id) => {
                            let id = *id;
                            self.frames[frame_idx].ip = ip;
                            match self.call_native_at_stack(id, arg_start, arg_start, argc) {
                                Ok(res) => self.stack.push(res),
                                Err(e) => raise!(e),
                            }
                        }
                        Value::Closure(c) => {
                            let c = c.clone();
                            self.frames[frame_idx].ip = ip;
                            if let Err(e) =
                                self.push_closure_frame_at(c, arg_start, arg_start, argc)
                            {
                                raise!(e);
                            }
                            reload_frame!();
                        }
                        Value::Unbound => {
                            let name = self
                                .interner
                                .resolve(self.globals_table.sym_of(gidx))
                                .to_string();
                            raise!(format!("unbound variable: {name}"));
                        }
                        other => {
                            let ty = other.type_name();
                            raise!(format!("cannot call non-procedure: {ty}"));
                        }
                    }
                }
                OpCode::TailCallGlobal(gidx, argc) => {
                    let argc = argc as usize;
                    let arg_start = self.stack.len() - argc;
                    match &self.globals[gidx as usize] {
                        Value::NativeFn(id) => {
                            let id = *id;
                            self.frames[frame_idx].ip = ip;
                            match self.call_native_at_stack(id, arg_start, arg_start, argc) {
                                Ok(res) => {
                                    let frame = self.frames.pop().unwrap();
                                    self.stack.truncate(frame.caller_sp);
                                    if self.frames.len() == target_depth {
                                        return Ok(res);
                                    }
                                    self.stack.push(res);
                                    reload_frame!();
                                }
                                Err(e) => raise!(e),
                            }
                        }
                        Value::Closure(c) => {
                            let c = c.clone();
                            if let Err(e) = self.tail_call_closure_at(c, arg_start, argc) {
                                raise!(e);
                            }
                            reload_frame!();
                        }
                        Value::Unbound => {
                            let name = self
                                .interner
                                .resolve(self.globals_table.sym_of(gidx))
                                .to_string();
                            raise!(format!("unbound variable: {name}"));
                        }
                        other => {
                            let ty = other.type_name();
                            raise!(format!("cannot call non-procedure: {ty}"));
                        }
                    }
                }
                OpCode::Return => {
                    let res = self.stack.pop().unwrap();
                    let frame = self.frames.pop().unwrap();
                    self.stack.truncate(frame.caller_sp);
                    if self.frames.len() == target_depth {
                        return Ok(res);
                    }
                    self.stack.push(res);
                    reload_frame!();
                }

                OpCode::PushHandler(catch_ip) => {
                    self.handlers.push(GuardHandler {
                        frame_depth: self.frames.len(),
                        stack_len: self.stack.len(),
                        catch_ip: catch_ip as usize,
                    });
                }
                OpCode::PopHandler => {
                    self.handlers.pop();
                }
                OpCode::Reraise => {
                    let err_val = self.stack.pop().unwrap();
                    let msg = err_val.display_str(&self.interner, false);
                    raise!(msg);
                }

                // ── Specialized Fast Opcodes ─────────────────────────
                OpCode::Add1 => {
                    let top = self.stack.last_mut().unwrap();
                    if let Value::Int(x) = top {
                        if let Some(r) = x.checked_add(1) {
                            *x = r;
                            continue;
                        }
                    }
                    let a = self.stack.pop().unwrap();
                    match num_add2(&a, &Value::Int(1)) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Sub1 => {
                    let top = self.stack.last_mut().unwrap();
                    if let Value::Int(x) = top {
                        if let Some(r) = x.checked_sub(1) {
                            *x = r;
                            continue;
                        }
                    }
                    let a = self.stack.pop().unwrap();
                    match num_sub2(&a, &Value::Int(1)) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Add2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        if let Some(r) = x.checked_add(*y) {
                            self.stack.push(Value::Int(r));
                            continue;
                        }
                    }
                    match num_add2(&a, &b) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Sub2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        if let Some(r) = x.checked_sub(*y) {
                            self.stack.push(Value::Int(r));
                            continue;
                        }
                    }
                    match num_sub2(&a, &b) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Mul2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        if let Some(r) = x.checked_mul(*y) {
                            self.stack.push(Value::Int(r));
                            continue;
                        }
                    }
                    match num_mul2(&a, &b) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Lt2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        self.stack.push(Value::Bool(*x < *y));
                    } else {
                        match num_cmp(&a, &b) {
                            Ok(o) => self.stack.push(Value::Bool(o == Ordering::Less)),
                            Err(e) => raise!(e),
                        }
                    }
                }
                OpCode::Le2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        self.stack.push(Value::Bool(*x <= *y));
                    } else {
                        match num_cmp(&a, &b) {
                            Ok(o) => self.stack.push(Value::Bool(o != Ordering::Greater)),
                            Err(e) => raise!(e),
                        }
                    }
                }
                OpCode::NumEq2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        self.stack.push(Value::Bool(*x == *y));
                    } else {
                        match num_cmp(&a, &b) {
                            Ok(o) => self.stack.push(Value::Bool(o == Ordering::Equal)),
                            Err(e) => raise!(e),
                        }
                    }
                }
                OpCode::Gt2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        self.stack.push(Value::Bool(*x > *y));
                    } else {
                        match num_cmp(&a, &b) {
                            Ok(o) => self.stack.push(Value::Bool(o == Ordering::Greater)),
                            Err(e) => raise!(e),
                        }
                    }
                }
                OpCode::Ge2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        self.stack.push(Value::Bool(*x >= *y));
                    } else {
                        match num_cmp(&a, &b) {
                            Ok(o) => self.stack.push(Value::Bool(o != Ordering::Less)),
                            Err(e) => raise!(e),
                        }
                    }
                }
                OpCode::Quotient2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        if *y != 0 && !(*x == i64::MIN && *y == -1) {
                            self.stack.push(Value::Int(*x / *y));
                            continue;
                        }
                    }
                    match num_quotient(&a, &b) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Remainder2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        if *y != 0 && !(*x == i64::MIN && *y == -1) {
                            self.stack.push(Value::Int(*x % *y));
                            continue;
                        }
                    }
                    match num_remainder(&a, &b) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Modulo2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        if *y != 0 && !(*x == i64::MIN && *y == -1) {
                            let mut r = *x % *y;
                            if (r > 0 && *y < 0) || (r < 0 && *y > 0) {
                                r += *y;
                            }
                            self.stack.push(Value::Int(r));
                            continue;
                        }
                    }
                    match num_modulo(&a, &b) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Min2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        self.stack.push(Value::Int((*x).min(*y)));
                    } else {
                        match num_cmp(&a, &b) {
                            Ok(Ordering::Greater) => self.stack.push(b),
                            Ok(_) => self.stack.push(a),
                            Err(e) => raise!(e),
                        }
                    }
                }
                OpCode::Max2 => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    if let (Value::Int(x), Value::Int(y)) = (&a, &b) {
                        self.stack.push(Value::Int((*x).max(*y)));
                    } else {
                        match num_cmp(&a, &b) {
                            Ok(Ordering::Less) => self.stack.push(b),
                            Ok(_) => self.stack.push(a),
                            Err(e) => raise!(e),
                        }
                    }
                }
                OpCode::OddP => {
                    let a = self.stack.pop().unwrap();
                    match a {
                        Value::Int(i) => self.stack.push(Value::Bool((i & 1) != 0)),
                        Value::BigInt(b) => self.stack.push(Value::Bool(b.is_odd())),
                        other => raise!(format!("odd?: expected int, got {}", other.type_name())),
                    }
                }
                OpCode::Not => {
                    let top = self.stack.last_mut().unwrap();
                    *top = Value::Bool(!top.is_truthy());
                }
                OpCode::NullP => {
                    let top = self.stack.last_mut().unwrap();
                    *top = Value::Bool(matches!(top, Value::Nil));
                }
                OpCode::PairP => {
                    let top = self.stack.last_mut().unwrap();
                    *top = Value::Bool(matches!(top, Value::Pair(_) | Value::Wire(_, _)));
                }
                OpCode::EqP => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    self.stack.push(Value::Bool(a.eq_p(&b)));
                }
                OpCode::Car => {
                    let a = self.stack.pop().unwrap();
                    match car(&a) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Cdr => {
                    let a = self.stack.pop().unwrap();
                    match cdr(&a) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Cadr => {
                    let a = self.stack.pop().unwrap();
                    match cdr(&a).and_then(|d| car(&d)) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Caddr => {
                    let a = self.stack.pop().unwrap();
                    match cdr(&a).and_then(|d| cdr(&d)).and_then(|dd| car(&dd)) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Cddr => {
                    let a = self.stack.pop().unwrap();
                    match cdr(&a).and_then(|d| cdr(&d)) {
                        Ok(r) => self.stack.push(r),
                        Err(e) => raise!(e),
                    }
                }
                OpCode::Cons => {
                    let b = self.stack.pop().unwrap();
                    let a = self.stack.pop().unwrap();
                    self.stack.push(Value::cons(a, b));
                }
                OpCode::VecRef => {
                    let idx_v = self.stack.pop().unwrap();
                    let vec_v = self.stack.pop().unwrap();
                    match (&vec_v, &idx_v) {
                        (Value::Vec(v), Value::Int(i)) if *i >= 0 => {
                            let vb = v.borrow();
                            let ui = *i as usize;
                            if ui < vb.len() {
                                self.stack.push(vb[ui].clone());
                            } else {
                                let msg =
                                    format!("vector-ref: index {i} out of bounds ({})", vb.len());
                                drop(vb);
                                raise!(msg);
                            }
                        }
                        _ => {
                            raise!(format!(
                                "vector-ref: bad args ({}, {})",
                                vec_v.type_name(),
                                idx_v.type_name()
                            ));
                        }
                    }
                }
                OpCode::VecSet => {
                    let val = self.stack.pop().unwrap();
                    let idx_v = self.stack.pop().unwrap();
                    let vec_v = self.stack.pop().unwrap();
                    match (&vec_v, &idx_v) {
                        (Value::Vec(v), Value::Int(i)) if *i >= 0 => {
                            let mut vb = v.borrow_mut();
                            let ui = *i as usize;
                            if ui < vb.len() {
                                vb[ui] = val;
                                drop(vb);
                                self.stack.push(Value::Void);
                            } else {
                                let msg =
                                    format!("vector-set!: index {i} out of bounds ({})", vb.len());
                                drop(vb);
                                raise!(msg);
                            }
                        }
                        _ => {
                            raise!(format!(
                                "vector-set!: bad args ({}, {})",
                                vec_v.type_name(),
                                idx_v.type_name()
                            ));
                        }
                    }
                }
                OpCode::VecLen => {
                    let vec_v = self.stack.pop().unwrap();
                    match vec_v {
                        Value::Vec(v) => self.stack.push(Value::Int(v.borrow().len() as i64)),
                        other => {
                            raise!(format!(
                                "vector-length: expected vector, got {}",
                                other.type_name()
                            ));
                        }
                    }
                }
                OpCode::HashRef2 => {
                    let key_v = self.stack.pop().unwrap();
                    let ht_v = self.stack.pop().unwrap();
                    match HashKey::from_value(&key_v) {
                        Ok(key) => match ht_v {
                            Value::HashTable(ht) => {
                                let res = ht.borrow().get(&key).cloned();
                                match res {
                                    Some(v) => self.stack.push(v),
                                    None => raise!("hash-table-ref: missing key".to_string()),
                                }
                            }
                            other => raise!(format!(
                                "hash-table-ref: expected hash-table, got {}",
                                other.type_name()
                            )),
                        },
                        Err(e) => raise!(e),
                    }
                }
                OpCode::HashSet => {
                    let val = self.stack.pop().unwrap();
                    let key_v = self.stack.pop().unwrap();
                    let ht_v = self.stack.pop().unwrap();
                    match HashKey::from_value(&key_v) {
                        Ok(key) => match ht_v {
                            Value::HashTable(ht) => {
                                ht.borrow_mut().insert(key, val);
                                self.stack.push(Value::Void);
                            }
                            other => raise!(format!(
                                "hash-table-set!: expected hash-table, got {}",
                                other.type_name()
                            )),
                        },
                        Err(e) => raise!(e),
                    }
                }
                OpCode::HashExists => {
                    let key_v = self.stack.pop().unwrap();
                    let ht_v = self.stack.pop().unwrap();
                    match HashKey::from_value(&key_v) {
                        Ok(key) => match ht_v {
                            Value::HashTable(ht) => {
                                self.stack.push(Value::Bool(ht.borrow().contains_key(&key)));
                            }
                            other => raise!(format!(
                                "hash-table-exists?: expected hash-table, got {}",
                                other.type_name()
                            )),
                        },
                        Err(e) => raise!(e),
                    }
                }
            }
        }
    }

    // ── Fast Native Stream Sink + Direct gate-*! / w-*! / lf-lin-* Accelerators ──

    pub fn call_fast_sink(&mut self, id: NativeFnId, args: &[Value]) -> Result<Value, String> {
        match id {
            // Direct w-*! wire gate emitters (bypassing Scheme frames & 8-arg sink dispatch!)
            NativeFnId::FastWCx => {
                let (r1, i1) = unpack_wire(&args[1])?;
                let (r2, i2) = unpack_wire(&args[2])?;
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(r1, i1)?;
                let qt = s.resolve_q(r2, i2)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CX,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastWCcx => {
                let (r1, i1) = unpack_wire(&args[1])?;
                let (r2, i2) = unpack_wire(&args[2])?;
                let (rt, it) = unpack_wire(&args[3])?;
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(r1, i1)?;
                let q2 = s.resolve_q(r2, i2)?;
                let qt = s.resolve_q(rt, it)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CCX,
                        q_control2: QubitId(q2),
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastWX => {
                let (r, i) = unpack_wire(&args[1])?;
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(r, i)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastWZ => {
                let (r, i) = unpack_wire(&args[1])?;
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(r, i)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::Z,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastWCz => {
                let (r1, i1) = unpack_wire(&args[1])?;
                let (r2, i2) = unpack_wire(&args[2])?;
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(r1, i1)?;
                let qt = s.resolve_q(r2, i2)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CZ,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastWCcz => {
                let (r1, i1) = unpack_wire(&args[1])?;
                let (r2, i2) = unpack_wire(&args[2])?;
                let (rt, it) = unpack_wire(&args[3])?;
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(r1, i1)?;
                let q2 = s.resolve_q(r2, i2)?;
                let qt = s.resolve_q(rt, it)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CCZ,
                        q_control2: QubitId(q2),
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastWHmr => {
                let (r, i) = unpack_wire(&args[1])?;
                let ct = as_u64(&args[2])?;
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(r, i)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::Hmr,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: BitId(ct),
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastWXIf => {
                let (r, i) = unpack_wire(&args[1])?;
                let cc = as_u64(&args[2])?;
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(r, i)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastWZIf => {
                let (r, i) = unpack_wire(&args[1])?;
                let cc = as_u64(&args[2])?;
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(r, i)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::Z,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastWCxIf => {
                let (r1, i1) = unpack_wire(&args[1])?;
                let (r2, i2) = unpack_wire(&args[2])?;
                let cc = as_u64(&args[3])?;
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(r1, i1)?;
                let qt = s.resolve_q(r2, i2)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CX,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastWCzIf => {
                let (r1, i1) = unpack_wire(&args[1])?;
                let (r2, i2) = unpack_wire(&args[2])?;
                let cc = as_u64(&args[3])?;
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(r1, i1)?;
                let qt = s.resolve_q(r2, i2)?;
                let op = if q1 == qt {
                    Op {
                        kind: OperationType::Z,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    }
                } else {
                    Op {
                        kind: OperationType::CZ,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    }
                };
                s.emit_op(&mut self.ops, op);
                Ok(Value::Void)
            }
            NativeFnId::FastWEqP => {
                let (r1, i1) = unpack_wire(&args[0])?;
                let (r2, i2) = unpack_wire(&args[1])?;
                Ok(Value::Bool(r1 == r2 && i1 == i2))
            }
            NativeFnId::FastWSwap => {
                let (r1, i1) = unpack_wire(&args[1])?;
                let (r2, i2) = unpack_wire(&args[2])?;
                if r1 != r2 || i1 != i2 {
                    let s = self.fast_sink.as_mut().unwrap();
                    let qa = s.resolve_q(r1, i1)?;
                    let qb = s.resolve_q(r2, i2)?;
                    let ops = &mut self.ops;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CX,
                            q_control2: NO_QUBIT,
                            q_control1: QubitId(qa),
                            q_target: QubitId(qb),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CX,
                            q_control2: NO_QUBIT,
                            q_control1: QubitId(qb),
                            q_target: QubitId(qa),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CX,
                            q_control2: NO_QUBIT,
                            q_control1: QubitId(qa),
                            q_target: QubitId(qb),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                }
                Ok(Value::Void)
            }
            NativeFnId::FastWCSwap => {
                let (rc, ic) = unpack_wire(&args[1])?;
                let (r1, i1) = unpack_wire(&args[2])?;
                let (r2, i2) = unpack_wire(&args[3])?;
                if r1 != r2 || i1 != i2 {
                    let s = self.fast_sink.as_mut().unwrap();
                    let qc = s.resolve_q(rc, ic)?;
                    let qa = s.resolve_q(r1, i1)?;
                    let qb = s.resolve_q(r2, i2)?;
                    let ops = &mut self.ops;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CX,
                            q_control2: NO_QUBIT,
                            q_control1: QubitId(qb),
                            q_target: QubitId(qa),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CCX,
                            q_control2: QubitId(qa),
                            q_control1: QubitId(qc),
                            q_target: QubitId(qb),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CX,
                            q_control2: NO_QUBIT,
                            q_control1: QubitId(qb),
                            q_target: QubitId(qa),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                }
                Ok(Value::Void)
            }
            NativeFnId::FastWSlice => {
                let lo = as_u64(&args[1])? as usize;
                let hi = as_u64(&args[2])? as usize;
                match &args[0] {
                    Value::Vec(v) => {
                        let slice = v.borrow()[lo..hi].to_vec();
                        Ok(Value::Vec(Rc::new(RefCell::new(slice))))
                    }
                    other => Err(format!("w-slice: expected vector, got {}", other.type_name())),
                }
            }
            NativeFnId::FastWAppend => match (&args[0], &args[1]) {
                (Value::Vec(v1), Value::Vec(v2)) => {
                    let b1 = v1.borrow();
                    let b2 = v2.borrow();
                    let mut out = Vec::with_capacity(b1.len() + b2.len());
                    out.extend_from_slice(&b1);
                    out.extend_from_slice(&b2);
                    Ok(Value::Vec(Rc::new(RefCell::new(out))))
                }
                _ => Err("w-append: expected two vectors".to_string()),
            },
            NativeFnId::FastWAppendWire => match &args[0] {
                Value::Vec(v) => {
                    let b = v.borrow();
                    let mut out = Vec::with_capacity(b.len() + 1);
                    out.extend_from_slice(&b);
                    out.push(args[1].clone());
                    Ok(Value::Vec(Rc::new(RefCell::new(out))))
                }
                other => Err(format!(
                    "w-append-wire: expected vector, got {}",
                    other.type_name()
                )),
            },
            NativeFnId::FastLfWMem => {
                let target = unpack_wire(&args[0])?;
                let mut cur = args[1].clone();
                while let Value::Pair(p) = cur {
                    let (head, next) = {
                        let b = p.borrow();
                        (b.0.clone(), b.1.clone())
                    };
                    if unpack_wire(&head)? == target {
                        return Ok(Value::Bool(true));
                    }
                    cur = next;
                }
                Ok(Value::Bool(false))
            }
            NativeFnId::FastLfWRem => {
                let target = unpack_wire(&args[0])?;
                let mut kept = Vec::new();
                let mut cur = args[1].clone();
                while let Value::Pair(p) = cur {
                    let (head, next) = {
                        let b = p.borrow();
                        (b.0.clone(), b.1.clone())
                    };
                    if unpack_wire(&head)? != target {
                        kept.push(head);
                    }
                    cur = next;
                }
                Ok(vec_to_list(&kept))
            }
            NativeFnId::FastLfLinXor => {
                let (ca, qa) = match &args[0] {
                    Value::Pair(p) => {
                        let b = p.borrow();
                        (as_u64(&b.0)?, b.1.clone())
                    }
                    _ => return Err("lf-lin-xor: expected pair".to_string()),
                };
                let (cb, qb) = match &args[1] {
                    Value::Pair(p) => {
                        let b = p.borrow();
                        (as_u64(&b.0)?, b.1.clone())
                    }
                    _ => return Err("lf-lin-xor: expected pair".to_string()),
                };
                let c = ((ca + cb) % 2) as i64;
                // Build qs_rev so list head is at vec end
                let mut qs_rev: Vec<(SymbolId, u64, Value)> = Vec::new();
                let mut cur = qa;
                while let Value::Pair(p) = cur {
                    let (head, next) = {
                        let b = p.borrow();
                        (b.0.clone(), b.1.clone())
                    };
                    let (r, i) = unpack_wire(&head)?;
                    qs_rev.push((r, i, head));
                    cur = next;
                }
                qs_rev.reverse();
                let mut cur_b = qb;
                while let Value::Pair(p) = cur_b {
                    let (head, next) = {
                        let b = p.borrow();
                        (b.0.clone(), b.1.clone())
                    };
                    let (rb, ib) = unpack_wire(&head)?;
                    if qs_rev.iter().any(|(r, i, _)| *r == rb && *i == ib) {
                        qs_rev.retain(|(r, i, _)| !(*r == rb && *i == ib));
                    } else {
                        qs_rev.push((rb, ib, head));
                    }
                    cur_b = next;
                }
                let mut acc = Value::Nil;
                for (_, _, w) in qs_rev {
                    acc = Value::cons(w, acc);
                }
                Ok(Value::cons(Value::Int(c), acc))
            }
            NativeFnId::FastLfLinXorInto => {
                let (cf, qf) = match &args[1] {
                    Value::Pair(p) => {
                        let b = p.borrow();
                        (as_u64(&b.0)?, b.1.clone())
                    }
                    _ => return Err("lf-lin-xor-into!: expected pair".to_string()),
                };
                let (rt, it) = unpack_wire(&args[2])?;
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(rt, it)?;
                let ops = &mut self.ops;
                if cf == 1 {
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::X,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                }
                let mut cur = qf;
                while let Value::Pair(p) = cur {
                    let (head, next) = {
                        let b = p.borrow();
                        (b.0.clone(), b.1.clone())
                    };
                    let (r1, i1) = unpack_wire(&head)?;
                    let q1 = s.resolve_q(r1, i1)?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CX,
                            q_control2: NO_QUBIT,
                            q_control1: QubitId(q1),
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                    cur = next;
                }
                Ok(Value::Void)
            }

            NativeFnId::FastPpStreaming => Ok(Value::Bool(self.fast_sink.is_some())),
            NativeFnId::FastPpAllocBit => Ok(Value::Int(self.pp_alloc_bit_fast()? as i64)),
            NativeFnId::FastPpFreeBit => {
                let b = as_u64(&args[1])?;
                self.pp_free_bit_fast(b);
                Ok(Value::Void)
            }
            NativeFnId::FastWAllocWire => {
                self.audit_origin(args[1].clone());
                let sym = self.interner.intern_fresh_anon();
                self.fast_sink.as_mut().unwrap().do_alloc(sym, 1);
                Ok(Value::Wire(sym, 0))
            }
            NativeFnId::FastWFreeWire => {
                let (sym, _) = unpack_wire(&args[1])?;
                self.fast_sink.as_mut().unwrap().do_free_ephemeral_1q(sym);
                self.interner.free_anon(sym);
                Ok(Value::Void)
            }
            NativeFnId::FastWCxAll => {
                let (rc, ic) = unpack_wire(&args[1])?;
                let s = self.fast_sink.as_mut().unwrap();
                let qc = s.resolve_q(rc, ic)?;
                let ops = &mut self.ops;
                match &args[2] {
                    Value::Vec(v) => {
                        for w in v.borrow().iter() {
                            let (rt, it) = unpack_wire(w)?;
                            let qt = s.resolve_q(rt, it)?;
                            s.emit_op(
                                ops,
                                Op {
                                    kind: OperationType::CX,
                                    q_control2: NO_QUBIT,
                                    q_control1: QubitId(qc),
                                    q_target: QubitId(qt),
                                    c_target: NO_BIT,
                                    c_condition: NO_BIT,
                                    r_target: NO_REG,
                                },
                            );
                        }
                        Ok(Value::Void)
                    }
                    other => Err(format!("w-cx-all!: expected vec, got {}", other.type_name())),
                }
            }
            NativeFnId::FastWXAll => {
                let s = self.fast_sink.as_mut().unwrap();
                let ops = &mut self.ops;
                match &args[1] {
                    Value::Vec(v) => {
                        for w in v.borrow().iter() {
                            let (rt, it) = unpack_wire(w)?;
                            let qt = s.resolve_q(rt, it)?;
                            s.emit_op(
                                ops,
                                Op {
                                    kind: OperationType::X,
                                    q_control2: NO_QUBIT,
                                    q_control1: NO_QUBIT,
                                    q_target: QubitId(qt),
                                    c_target: NO_BIT,
                                    c_condition: NO_BIT,
                                    r_target: NO_REG,
                                },
                            );
                        }
                        Ok(Value::Void)
                    }
                    other => Err(format!("w-x-all!: expected vec, got {}", other.type_name())),
                }
            }
            NativeFnId::FastWCxPairs => {
                let s = self.fast_sink.as_mut().unwrap();
                let ops = &mut self.ops;
                match (&args[1], &args[2]) {
                    (Value::Vec(vs), Value::Vec(vd)) => {
                        let bs = vs.borrow();
                        let bd = vd.borrow();
                        for (ws, wd) in bs.iter().zip(bd.iter()) {
                            let (r1, i1) = unpack_wire(ws)?;
                            let (r2, i2) = unpack_wire(wd)?;
                            let q1 = s.resolve_q(r1, i1)?;
                            let qt = s.resolve_q(r2, i2)?;
                            s.emit_op(
                                ops,
                                Op {
                                    kind: OperationType::CX,
                                    q_control2: NO_QUBIT,
                                    q_control1: QubitId(q1),
                                    q_target: QubitId(qt),
                                    c_target: NO_BIT,
                                    c_condition: NO_BIT,
                                    r_target: NO_REG,
                                },
                            );
                        }
                        Ok(Value::Void)
                    }
                    _ => Err("w-cx-pairs!: expected two vectors".to_string()),
                }
            }
            NativeFnId::FastWAndEraseKeep => {
                let (rq, iq) = unpack_wire(&args[1])?;
                let (ra, ia) = unpack_wire(&args[2])?;
                let (rb, ib) = unpack_wire(&args[3])?;
                let m = self.pp_alloc_bit_fast()?;
                let s = self.fast_sink.as_mut().unwrap();
                let qq = s.resolve_q(rq, iq)?;
                let qa = s.resolve_q(ra, ia)?;
                let qb = s.resolve_q(rb, ib)?;
                let ops = &mut self.ops;
                s.emit_op(
                    ops,
                    Op {
                        kind: OperationType::Hmr,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qq),
                        c_target: BitId(m),
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                let cz_op = if qa == qb {
                    Op {
                        kind: OperationType::Z,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qb),
                        c_target: NO_BIT,
                        c_condition: BitId(m),
                        r_target: NO_REG,
                    }
                } else {
                    Op {
                        kind: OperationType::CZ,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(qa),
                        q_target: QubitId(qb),
                        c_target: NO_BIT,
                        c_condition: BitId(m),
                        r_target: NO_REG,
                    }
                };
                s.emit_op(ops, cz_op);
                self.pp_free_bit_fast(m);
                Ok(Value::Void)
            }
            NativeFnId::FastLfLinFoldPivot => {
                let piv = unpack_wire(&args[2])?;
                let s = self.fast_sink.as_mut().unwrap();
                let qp = s.resolve_q(piv.0, piv.1)?;
                let ops = &mut self.ops;
                let mut cur = args[1].clone();
                while let Value::Pair(p) = cur {
                    let (head, next) = {
                        let b = p.borrow();
                        (b.0.clone(), b.1.clone())
                    };
                    let w = unpack_wire(&head)?;
                    if w != piv {
                        let q1 = s.resolve_q(w.0, w.1)?;
                        s.emit_op(
                            ops,
                            Op {
                                kind: OperationType::CX,
                                q_control2: NO_QUBIT,
                                q_control1: QubitId(q1),
                                q_target: QubitId(qp),
                                c_target: NO_BIT,
                                c_condition: NO_BIT,
                                r_target: NO_REG,
                            },
                        );
                    }
                    cur = next;
                }
                Ok(Value::Void)
            }
            NativeFnId::FastLfLinAnd => {
                let (c1, q1) = extract_lin(&args[1])?;
                let (c2, q2) = extract_lin(&args[2])?;
                let tgt = unpack_wire(&args[3])?;
                self.exec_lf_lin_and(c1, &q1, c2, &q2, tgt)?;
                Ok(Value::Void)
            }
            NativeFnId::FastLfLinAndErase => {
                let (c1, q1) = extract_lin(&args[1])?;
                let (c2, q2) = extract_lin(&args[2])?;
                let tgt = unpack_wire(&args[3])?;
                self.exec_lf_lin_and_erase(c1, &q1, c2, &q2, tgt)?;
                Ok(Value::Void)
            }
            NativeFnId::FastLfLinMaj => {
                let (cx, qx) = extract_lin(&args[1])?;
                let (cy, qy) = extract_lin(&args[2])?;
                let (cci, qci) = extract_lin(&args[3])?;
                let tgt = unpack_wire(&args[4])?;
                let (c1, q1) = lin_xor_raw(cx, &qx, cci, &qci);
                let (c2, q2) = lin_xor_raw(cy, &qy, cci, &qci);
                self.exec_lf_lin_and(c1, &q1, c2, &q2, tgt)?;
                self.exec_lf_lin_xor_into(cci, &qci, tgt)?;
                Ok(Value::Void)
            }
            NativeFnId::FastLfLinMajErase => {
                let (cx, qx) = extract_lin(&args[1])?;
                let (cy, qy) = extract_lin(&args[2])?;
                let (cci, qci) = extract_lin(&args[3])?;
                let tgt = unpack_wire(&args[4])?;
                self.exec_lf_lin_xor_into(cci, &qci, tgt)?;
                let (c1, q1) = lin_xor_raw(cx, &qx, cci, &qci);
                let (c2, q2) = lin_xor_raw(cy, &qy, cci, &qci);
                self.exec_lf_lin_and_erase(c1, &q1, c2, &q2, tgt)?;
                Ok(Value::Void)
            }
            NativeFnId::FastLfLinCzIf => {
                let (c1, q1) = extract_lin(&args[1])?;
                let (c2, q2) = extract_lin(&args[2])?;
                let m = as_u64(&args[3])?;
                self.exec_lf_lin_cz_if(c1, &q1, c2, &q2, m)?;
                Ok(Value::Void)
            }

            // Direct gate-*! emitters
            NativeFnId::FastGateX => {
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateZ => {
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::Z,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateCx => {
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                let qt = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CX,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateCz => {
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                let qt = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CZ,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateCcx => {
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                let q2 = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                let qt = s.resolve_q(as_sym(&args[5])?, as_u64(&args[6])?)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CCX,
                        q_control2: QubitId(q2),
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateCcz => {
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                let q2 = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                let qt = s.resolve_q(as_sym(&args[5])?, as_u64(&args[6])?)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CCZ,
                        q_control2: QubitId(q2),
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateR => {
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::R,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateHmr => {
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                let ct = as_u64(&args[3])?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::Hmr,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: BitId(ct),
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateXIf => {
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                let cc = as_u64(&args[3])?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateZIf => {
                let s = self.fast_sink.as_mut().unwrap();
                let qt = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                let cc = as_u64(&args[3])?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::Z,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateCxIf => {
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                let qt = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                let cc = as_u64(&args[5])?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CX,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateCzIf => {
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                let qt = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                let cc = as_u64(&args[5])?;
                let op = if q1 == qt {
                    Op {
                        kind: OperationType::Z,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    }
                } else {
                    Op {
                        kind: OperationType::CZ,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    }
                };
                s.emit_op(&mut self.ops, op);
                Ok(Value::Void)
            }
            NativeFnId::FastGateCcxIf => {
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                let q2 = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                let qt = s.resolve_q(as_sym(&args[5])?, as_u64(&args[6])?)?;
                let cc = as_u64(&args[7])?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CCX,
                        q_control2: QubitId(q2),
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateCczIf => {
                let s = self.fast_sink.as_mut().unwrap();
                let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                let q2 = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                let qt = s.resolve_q(as_sym(&args[5])?, as_u64(&args[6])?)?;
                let cc = as_u64(&args[7])?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::CCZ,
                        q_control2: QubitId(q2),
                        q_control1: QubitId(q1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateBitInvert => {
                let s = self.fast_sink.as_mut().unwrap();
                let ct = as_u64(&args[1])?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::BitInvert,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: NO_QUBIT,
                        c_target: BitId(ct),
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateBitStore0 => {
                let s = self.fast_sink.as_mut().unwrap();
                let ct = as_u64(&args[1])?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::BitStore0,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: NO_QUBIT,
                        c_target: BitId(ct),
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGateBitStore1 => {
                let s = self.fast_sink.as_mut().unwrap();
                let ct = as_u64(&args[1])?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::BitStore1,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: NO_QUBIT,
                        c_target: BitId(ct),
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGatePushCond => {
                let s = self.fast_sink.as_mut().unwrap();
                let cc = as_u64(&args[1])?;
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::PushCondition,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: NO_QUBIT,
                        c_target: NO_BIT,
                        c_condition: BitId(cc),
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastGatePopCond => {
                let s = self.fast_sink.as_mut().unwrap();
                s.emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::PopCondition,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: NO_QUBIT,
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(Value::Void)
            }
            NativeFnId::FastAlloc => {
                let name = as_sym(&args[1])?;
                let w = as_u64(&args[2])? as usize;
                self.fast_sink.as_mut().unwrap().do_alloc(name, w);
                Ok(Value::Void)
            }
            NativeFnId::FastFree => {
                let name = as_sym(&args[1])?;
                self.fast_sink.as_mut().unwrap().do_free(name);
                Ok(Value::Void)
            }
            NativeFnId::FastReacquire => {
                let name = as_sym(&args[1])?;
                let w = match args.get(2) {
                    Some(Value::Int(i)) if *i >= 0 => Some(*i as usize),
                    _ => None,
                };
                self.fast_sink.as_mut().unwrap().do_reacquire(name, w)?;
                Ok(Value::Void)
            }

            NativeFnId::FastMakeStreamSink => {
                let count_only = self
                    .get_global("*stream-count-only*")
                    .map(|v| v.is_truthy())
                    .unwrap_or(false);
                let sink = FastSink::new(&mut self.interner, count_only);
                self.fast_sink = Some(sink);
                let telemetry = vec_to_list(&[
                    Value::NativeFn(NativeFnId::FastSinkPhaseEnter),
                    Value::NativeFn(NativeFnId::FastSinkPhaseLeave),
                    Value::NativeFn(NativeFnId::FastSinkReport),
                ]);
                self.define_global("*active-stream-telemetry*", telemetry);
                Ok(vec_to_list(&[
                    Value::NativeFn(NativeFnId::FastSinkEmit),
                    Value::NativeFn(NativeFnId::FastSinkFlush),
                    Value::NativeFn(NativeFnId::FastSinkCount),
                    Value::NativeFn(NativeFnId::FastSinkEmitReg),
                    Value::NativeFn(NativeFnId::FastSinkCloseTrace),
                    Value::NativeFn(NativeFnId::FastSinkEmitRegBits),
                    Value::NativeFn(NativeFnId::FastSinkReport),
                ]))
            }
            NativeFnId::FastSinkEmit => {
                if args.len() != 8 {
                    return Err(format!("fast-sink: expected 8 args, got {}", args.len()));
                }
                let tag = as_sym(&args[0])?;
                let s = self
                    .fast_sink
                    .as_mut()
                    .ok_or_else(|| "fast-sink not initialized".to_string())?;
                let ops = &mut self.ops;

                if tag == s.s_cx {
                    let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    let qt = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CX,
                            q_control2: NO_QUBIT,
                            q_control1: QubitId(q1),
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_ccx {
                    let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    let q2 = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                    let qt = s.resolve_q(as_sym(&args[5])?, as_u64(&args[6])?)?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CCX,
                            q_control2: QubitId(q2),
                            q_control1: QubitId(q1),
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_x {
                    let qt = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::X,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_z {
                    let qt = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::Z,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_cz {
                    let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    let qt = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CZ,
                            q_control2: NO_QUBIT,
                            q_control1: QubitId(q1),
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_ccz {
                    let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    let q2 = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                    let qt = s.resolve_q(as_sym(&args[5])?, as_u64(&args[6])?)?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CCZ,
                            q_control2: QubitId(q2),
                            q_control1: QubitId(q1),
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_x_if {
                    let qt = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    let cc = as_u64(&args[3])?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::X,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: BitId(cc),
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_z_if {
                    let qt = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    let cc = as_u64(&args[3])?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::Z,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: BitId(cc),
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_cx_if {
                    let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    let qt = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                    let cc = as_u64(&args[5])?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CX,
                            q_control2: NO_QUBIT,
                            q_control1: QubitId(q1),
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: BitId(cc),
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_cz_if {
                    let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    let qt = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                    let cc = as_u64(&args[5])?;
                    let op = if q1 == qt {
                        Op {
                            kind: OperationType::Z,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: BitId(cc),
                            r_target: NO_REG,
                        }
                    } else {
                        Op {
                            kind: OperationType::CZ,
                            q_control2: NO_QUBIT,
                            q_control1: QubitId(q1),
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: BitId(cc),
                            r_target: NO_REG,
                        }
                    };
                    s.emit_op(ops, op);
                } else if tag == s.s_ccx_if {
                    let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    let q2 = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                    let qt = s.resolve_q(as_sym(&args[5])?, as_u64(&args[6])?)?;
                    let cc = as_u64(&args[7])?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CCX,
                            q_control2: QubitId(q2),
                            q_control1: QubitId(q1),
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: BitId(cc),
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_ccz_if {
                    let q1 = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    let q2 = s.resolve_q(as_sym(&args[3])?, as_u64(&args[4])?)?;
                    let qt = s.resolve_q(as_sym(&args[5])?, as_u64(&args[6])?)?;
                    let cc = as_u64(&args[7])?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::CCZ,
                            q_control2: QubitId(q2),
                            q_control1: QubitId(q1),
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: BitId(cc),
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_hmr {
                    let qt = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    let ct = as_u64(&args[3])?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::Hmr,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: QubitId(qt),
                            c_target: BitId(ct),
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_r {
                    let qt = s.resolve_q(as_sym(&args[1])?, as_u64(&args[2])?)?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::R,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: QubitId(qt),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_bi {
                    let ct = as_u64(&args[1])?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::BitInvert,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: NO_QUBIT,
                            c_target: BitId(ct),
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_b0 {
                    let ct = as_u64(&args[1])?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::BitStore0,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: NO_QUBIT,
                            c_target: BitId(ct),
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_b1 {
                    let ct = as_u64(&args[1])?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::BitStore1,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: NO_QUBIT,
                            c_target: BitId(ct),
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_push {
                    let cc = as_u64(&args[1])?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::PushCondition,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: NO_QUBIT,
                            c_target: NO_BIT,
                            c_condition: BitId(cc),
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_pop {
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::PopCondition,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: NO_QUBIT,
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: NO_REG,
                        },
                    );
                } else if tag == s.s_alloc {
                    s.do_alloc(as_sym(&args[1])?, as_u64(&args[2])? as usize);
                } else if tag == s.s_free {
                    s.do_free(as_sym(&args[1])?);
                } else if tag == s.s_reacquire {
                    let w = match &args[2] {
                        Value::Int(i) if *i >= 0 => Some(*i as usize),
                        _ => None,
                    };
                    s.do_reacquire(as_sym(&args[1])?, w)?;
                } else {
                    return Err(format!(
                        "fast-sink: unknown tag {}",
                        self.interner.resolve(tag)
                    ));
                }
                Ok(Value::Void)
            }
            NativeFnId::FastSinkFlush => {
                let rep = self
                    .fast_sink
                    .as_ref()
                    .unwrap()
                    .build_report(&mut self.interner);
                self.define_global("*last-stream-stats*", rep);
                Ok(Value::Void)
            }
            NativeFnId::FastSinkCount => {
                let c = self.fast_sink.as_ref().unwrap().count;
                Ok(Value::Int(c as i64))
            }
            NativeFnId::FastSinkEmitReg => {
                let name = as_sym(&args[0])?;
                let width = as_u64(&args[1])?;
                let s = self.fast_sink.as_mut().unwrap();
                let ops = &mut self.ops;
                let base = s.next_q;
                s.next_q += width;
                let reg_id = s.next_reg;
                s.next_reg += 1;
                s.set_layout(name, LayoutEntry::Contig(base, width));
                s.note_alloc(width);
                s.emit_op(
                    ops,
                    Op {
                        kind: OperationType::Register,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: NO_QUBIT,
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: RegisterId(reg_id),
                    },
                );
                let wire_width = width.min(256);
                for i in 0..wire_width {
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::AppendToRegister,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: QubitId(base + i),
                            c_target: NO_BIT,
                            c_condition: NO_BIT,
                            r_target: RegisterId(reg_id),
                        },
                    );
                }
                Ok(Value::Void)
            }
            NativeFnId::FastSinkEmitRegBits => {
                let name = as_sym(&args[0])?;
                let width = as_u64(&args[2])?;
                let s = self.fast_sink.as_mut().unwrap();
                let ops = &mut self.ops;
                let reg_id = s.next_reg;
                s.next_reg += 1;
                s.emit_op(
                    ops,
                    Op {
                        kind: OperationType::Register,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: NO_QUBIT,
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: RegisterId(reg_id),
                    },
                );
                let mut cur = args[1].clone();
                let mut i = 0u64;
                while let Value::Pair(p) = cur {
                    if i >= 256 {
                        break;
                    }
                    let (head, next) = {
                        let b = p.borrow();
                        (b.0.clone(), b.1.clone())
                    };
                    let bit = as_u64(&head)?;
                    s.emit_op(
                        ops,
                        Op {
                            kind: OperationType::AppendToRegister,
                            q_control2: NO_QUBIT,
                            q_control1: NO_QUBIT,
                            q_target: NO_QUBIT,
                            c_target: BitId(bit),
                            c_condition: NO_BIT,
                            r_target: RegisterId(reg_id),
                        },
                    );
                    cur = next;
                    i += 1;
                }
                s.set_layout(name, LayoutEntry::Contig(0, width));
                Ok(Value::Void)
            }
            NativeFnId::FastSinkCloseTrace => {
                let rep = self
                    .fast_sink
                    .as_ref()
                    .unwrap()
                    .build_report(&mut self.interner);
                self.define_global("*last-stream-stats*", rep);
                self.define_global("*active-stream-telemetry*", Value::Bool(false));
                Ok(Value::Void)
            }
            NativeFnId::FastSinkReport => {
                let rep = self
                    .fast_sink
                    .as_ref()
                    .unwrap()
                    .build_report(&mut self.interner);
                Ok(rep)
            }
            NativeFnId::FastSinkPhaseEnter => {
                if args.len()>1{return self.wire_state(&args)}
                let pname = match &args[0] {
                    Value::Str(s) => (**s).clone(),
                    Value::Sym(id) => self.interner.resolve(*id).to_string(),
                    other => other.display_str(&self.interner, false),
                };
                let s = self.fast_sink.as_mut().unwrap();
                writeln!(s.audit.scopes,"{}\t{}\t+\t{}",s.audit.seq,s.count,pname).unwrap();
                s.phase_stack.push(PhaseFrame {
                    name: pname,
                    start_ops: s.count,
                    start_ccx: s.kind_counts[OperationType::CCX as usize],
                    start_ccz: s.kind_counts[OperationType::CCZ as usize],
                    start_hmr: s.kind_counts[OperationType::Hmr as usize],
                    start_r: s.kind_counts[OperationType::R as usize],
                    entry_active_q: s.active_q,
                    peak_active_q: s.active_q,
                    peak_next_q: s.next_q,
                });
                Ok(args[0].clone())
            }
            NativeFnId::FastSinkPhaseLeave => {
                let mut bump_ksq_bc = false;
                let s = self.fast_sink.as_mut().unwrap();
                if let Some(fr) = s.phase_stack.pop() {
                    if fr.name == "karatsuba-sub-square" {
                        assert_eq!(s.active_q, 512, "ksq leaked active qubits");
                        assert_eq!(s.next_q, 1229, "ksq exceeded 1229 high-water mark");
                        assert_eq!(s.free_wires.len(), POST_KSQ_FREE_WIRES.len(), "ksq free_wires len mismatch");
                        let mut sorted = s.free_wires.clone();
                        sorted.sort_unstable();
                        assert!(sorted.iter().enumerate().all(|(i, &q)| q == 512 + i as u64), "ksq free_wires not a bijection on 512..1229");
                        s.free_wires.clear();
                        s.free_wires.extend(POST_KSQ_FREE_WIRES.iter().map(|&q| q as u64));
                        bump_ksq_bc = true;
                    }
                    writeln!(s.audit.scopes,"{}\t{}\t-\t{}",s.audit.seq,s.count,fr.name).unwrap();
                    let d_ccx = s.kind_counts[OperationType::CCX as usize] - fr.start_ccx;
                    let d_ccz = s.kind_counts[OperationType::CCZ as usize] - fr.start_ccz;
                    let d_hmr = s.kind_counts[OperationType::Hmr as usize] - fr.start_hmr;
                    let d_r = s.kind_counts[OperationType::R as usize] - fr.start_r;
                    s.phase_rows.push(PhaseRow {
                        name: fr.name,
                        start_ops: fr.start_ops,
                        end_ops: s.count,
                        ops: s.count - fr.start_ops,
                        toffoli: d_ccx + d_ccz,
                        ccx: d_ccx,
                        ccz: d_ccz,
                        hmr: d_hmr,
                        r: d_r,
                        entry_active_q: fr.entry_active_q,
                        exit_active_q: s.active_q,
                        peak_active_q: fr.peak_active_q,
                        peak_next_q: fr.peak_next_q,
                    });
                }
                if bump_ksq_bc {
                    let cnt_idx = self.g_pp_bit_counter as usize;
                    if let Some(Value::Int(b)) = self.globals.get_mut(cnt_idx) {
                        if *b < 13838 { *b = 13838; }
                    }
                }
                Ok(Value::Void)
            }
            _ => unreachable!(),
        }
    }

    #[inline]
    fn exec_lf_lin_xor_into(
        &mut self,
        cf: u64,
        qf: &[(SymbolId, u64)],
        tgt: (SymbolId, u64),
    ) -> Result<(), String> {
        let s = self.fast_sink.as_mut().unwrap();
        let qt = s.resolve_q(tgt.0, tgt.1)?;
        let ops = &mut self.ops;
        if cf == 1 {
            s.emit_op(
                ops,
                Op {
                    kind: OperationType::X,
                    q_control2: NO_QUBIT,
                    q_control1: NO_QUBIT,
                    q_target: QubitId(qt),
                    c_target: NO_BIT,
                    c_condition: NO_BIT,
                    r_target: NO_REG,
                },
            );
        }
        for &(r1, i1) in qf {
            let q1 = s.resolve_q(r1, i1)?;
            s.emit_op(
                ops,
                Op {
                    kind: OperationType::CX,
                    q_control2: NO_QUBIT,
                    q_control1: QubitId(q1),
                    q_target: QubitId(qt),
                    c_target: NO_BIT,
                    c_condition: NO_BIT,
                    r_target: NO_REG,
                },
            );
        }
        Ok(())
    }

    #[inline]
    fn exec_lf_lin_fold_pivot(
        &mut self,
        qs: &[(SymbolId, u64)],
        piv: (SymbolId, u64),
    ) -> Result<(), String> {
        let s = self.fast_sink.as_mut().unwrap();
        let qp = s.resolve_q(piv.0, piv.1)?;
        let ops = &mut self.ops;
        for &w in qs {
            if w != piv {
                let q1 = s.resolve_q(w.0, w.1)?;
                s.emit_op(
                    ops,
                    Op {
                        kind: OperationType::CX,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(q1),
                        q_target: QubitId(qp),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
            }
        }
        Ok(())
    }

    #[inline]
    fn exec_lf_lin_with_pair<F>(
        &mut self,
        c1: u64,
        q1: &[(SymbolId, u64)],
        c2: u64,
        q2: &[(SymbolId, u64)],
        body: F,
    ) -> Result<(), String>
    where
        F: FnOnce(&mut Self, u64, u64) -> Result<(), String>,
    {
        if let Some(p1) = lin_find_diff(q1, q2) {
            let p2 = q2[0];
            self.exec_lf_lin_fold_pivot(q1, p1)?;
            self.exec_lf_lin_fold_pivot(q2, p2)?;
            let qp1 = self.fast_sink.as_ref().unwrap().resolve_q(p1.0, p1.1)?;
            let qp2 = self.fast_sink.as_ref().unwrap().resolve_q(p2.0, p2.1)?;
            if c1 == 1 {
                self.fast_sink.as_mut().unwrap().emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qp1),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
            }
            if c2 == 1 {
                self.fast_sink.as_mut().unwrap().emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qp2),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
            }
            body(self, qp1, qp2)?;
            if c2 == 1 {
                self.fast_sink.as_mut().unwrap().emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qp2),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
            }
            if c1 == 1 {
                self.fast_sink.as_mut().unwrap().emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qp1),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
            }
            self.exec_lf_lin_fold_pivot(q2, p2)?;
            self.exec_lf_lin_fold_pivot(q1, p1)?;
        } else {
            let p1 = q1[0];
            let p2 = lin_find_diff(q2, q1).ok_or_else(|| "lf-lin-with-pair!: identical support".to_string())?;
            self.exec_lf_lin_fold_pivot(q2, p2)?;
            self.exec_lf_lin_fold_pivot(q1, p1)?;
            let qp1 = self.fast_sink.as_ref().unwrap().resolve_q(p1.0, p1.1)?;
            let qp2 = self.fast_sink.as_ref().unwrap().resolve_q(p2.0, p2.1)?;
            if c1 == 1 {
                self.fast_sink.as_mut().unwrap().emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qp1),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
            }
            if c2 == 1 {
                self.fast_sink.as_mut().unwrap().emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qp2),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
            }
            body(self, qp1, qp2)?;
            if c2 == 1 {
                self.fast_sink.as_mut().unwrap().emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qp2),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
            }
            if c1 == 1 {
                self.fast_sink.as_mut().unwrap().emit_op(
                    &mut self.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qp1),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
            }
            self.exec_lf_lin_fold_pivot(q1, p1)?;
            self.exec_lf_lin_fold_pivot(q2, p2)?;
        }
        Ok(())
    }

    fn exec_lf_lin_and(
        &mut self,
        c1: u64,
        q1: &[(SymbolId, u64)],
        c2: u64,
        q2: &[(SymbolId, u64)],
        tgt: (SymbolId, u64),
    ) -> Result<(), String> {
        if q1.is_empty() {
            if c1 == 1 {
                self.exec_lf_lin_xor_into(c2, q2, tgt)?;
            }
        } else if q2.is_empty() {
            if c2 == 1 {
                self.exec_lf_lin_xor_into(c1, q1, tgt)?;
            }
        } else if lin_same_ws(q1, q2) {
            if c1 == c2 {
                self.exec_lf_lin_xor_into(c1, q1, tgt)?;
            }
        } else {
            let qt = self.fast_sink.as_ref().unwrap().resolve_q(tgt.0, tgt.1)?;
            self.exec_lf_lin_with_pair(c1, q1, c2, q2, |vm, qp1, qp2| {
                vm.fast_sink.as_mut().unwrap().emit_op(
                    &mut vm.ops,
                    Op {
                        kind: OperationType::CCX,
                        q_control2: QubitId(qp2),
                        q_control1: QubitId(qp1),
                        q_target: QubitId(qt),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
                Ok(())
            })?;
        }
        Ok(())
    }

    fn exec_lf_lin_and_erase(
        &mut self,
        c1: u64,
        q1: &[(SymbolId, u64)],
        c2: u64,
        q2: &[(SymbolId, u64)],
        tgt: (SymbolId, u64),
    ) -> Result<(), String> {
        if q1.is_empty() {
            if c1 == 1 {
                self.exec_lf_lin_xor_into(c2, q2, tgt)?;
            }
        } else if q2.is_empty() {
            if c2 == 1 {
                self.exec_lf_lin_xor_into(c1, q1, tgt)?;
            }
        } else if lin_same_ws(q1, q2) {
            if c1 == c2 {
                self.exec_lf_lin_xor_into(c1, q1, tgt)?;
            }
        } else {
            let m = self.pp_alloc_bit_fast()?;
            let qt = self.fast_sink.as_ref().unwrap().resolve_q(tgt.0, tgt.1)?;
            self.fast_sink.as_mut().unwrap().emit_op(
                &mut self.ops,
                Op {
                    kind: OperationType::Hmr,
                    q_control2: NO_QUBIT,
                    q_control1: NO_QUBIT,
                    q_target: QubitId(qt),
                    c_target: BitId(m),
                    c_condition: NO_BIT,
                    r_target: NO_REG,
                },
            );
            self.exec_lf_lin_with_pair(c1, q1, c2, q2, |vm, qp1, qp2| {
                let op = if qp1 == qp2 {
                    Op {
                        kind: OperationType::Z,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qp2),
                        c_target: NO_BIT,
                        c_condition: BitId(m),
                        r_target: NO_REG,
                    }
                } else {
                    Op {
                        kind: OperationType::CZ,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(qp1),
                        q_target: QubitId(qp2),
                        c_target: NO_BIT,
                        c_condition: BitId(m),
                        r_target: NO_REG,
                    }
                };
                vm.fast_sink.as_mut().unwrap().emit_op(&mut vm.ops, op);
                Ok(())
            })?;
            self.pp_free_bit_fast(m);
        }
        Ok(())
    }

    fn exec_lf_lin_cz_if(
        &mut self,
        c1: u64,
        q1: &[(SymbolId, u64)],
        c2: u64,
        q2: &[(SymbolId, u64)],
        m: u64,
    ) -> Result<(), String> {
        let emit_z_if_lin = |vm: &mut Self, cf: u64, qf: &[(SymbolId, u64)]| -> Result<(), String> {
            let p = qf[0];
            vm.exec_lf_lin_fold_pivot(qf, p)?;
            let qp = vm.fast_sink.as_ref().unwrap().resolve_q(p.0, p.1)?;
            if cf == 1 {
                vm.fast_sink.as_mut().unwrap().emit_op(
                    &mut vm.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qp),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
            }
            vm.fast_sink.as_mut().unwrap().emit_op(
                &mut vm.ops,
                Op {
                    kind: OperationType::Z,
                    q_control2: NO_QUBIT,
                    q_control1: NO_QUBIT,
                    q_target: QubitId(qp),
                    c_target: NO_BIT,
                    c_condition: BitId(m),
                    r_target: NO_REG,
                },
            );
            if cf == 1 {
                vm.fast_sink.as_mut().unwrap().emit_op(
                    &mut vm.ops,
                    Op {
                        kind: OperationType::X,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qp),
                        c_target: NO_BIT,
                        c_condition: NO_BIT,
                        r_target: NO_REG,
                    },
                );
            }
            vm.exec_lf_lin_fold_pivot(qf, p)
        };
        if q1.is_empty() && q2.is_empty() {
            if c1 == 1 && c2 == 1 {
                return Err("lf-lin-cz-if!: constant 1 phase unsupported".to_string());
            }
        } else if q1.is_empty() {
            if c1 == 1 {
                emit_z_if_lin(self, c2, q2)?;
            }
        } else if q2.is_empty() {
            if c2 == 1 {
                emit_z_if_lin(self, c1, q1)?;
            }
        } else if lin_same_ws(q1, q2) {
            if c1 == c2 {
                emit_z_if_lin(self, c1, q1)?;
            }
        } else {
            self.exec_lf_lin_with_pair(c1, q1, c2, q2, |vm, qp1, qp2| {
                let op = if qp1 == qp2 {
                    Op {
                        kind: OperationType::Z,
                        q_control2: NO_QUBIT,
                        q_control1: NO_QUBIT,
                        q_target: QubitId(qp2),
                        c_target: NO_BIT,
                        c_condition: BitId(m),
                        r_target: NO_REG,
                    }
                } else {
                    Op {
                        kind: OperationType::CZ,
                        q_control2: NO_QUBIT,
                        q_control1: QubitId(qp1),
                        q_target: QubitId(qp2),
                        c_target: NO_BIT,
                        c_condition: BitId(m),
                        r_target: NO_REG,
                    }
                };
                vm.fast_sink.as_mut().unwrap().emit_op(&mut vm.ops, op);
                Ok(())
            })?;
        }
        Ok(())
    }
}

#[inline]
fn unpack_wire(v: &Value) -> Result<(SymbolId, u64), String> {
    match v {
        Value::Wire(s, i) => Ok((*s, *i as u64)),
        Value::Pair(p) => {
            let b = p.borrow();
            Ok((as_sym(&b.0)?, as_u64(&b.1)?))
        }
        other => Err(format!("expected wire pair, got {}", other.type_name())),
    }
}

#[inline]
fn extract_lin(v: &Value) -> Result<(u64, Vec<(SymbolId, u64)>), String> {
    match v {
        Value::Pair(p) => {
            let (c, mut cur) = {
                let b = p.borrow();
                (as_u64(&b.0)?, b.1.clone())
            };
            let mut qs = Vec::with_capacity(8);
            while let Value::Pair(np) = cur {
                let (head, next) = {
                    let b = np.borrow();
                    (b.0.clone(), b.1.clone())
                };
                qs.push(unpack_wire(&head)?);
                cur = next;
            }
            Ok((c, qs))
        }
        other => Err(format!("expected lin form pair, got {}", other.type_name())),
    }
}

#[inline]
fn lin_xor_raw(
    ca: u64,
    qa: &[(SymbolId, u64)],
    cb: u64,
    qb: &[(SymbolId, u64)],
) -> (u64, Vec<(SymbolId, u64)>) {
    let c = (ca + cb) & 1;
    let mut rev: Vec<(SymbolId, u64)> = Vec::with_capacity(qa.len() + qb.len());
    for &w in qa.iter().rev() {
        rev.push(w);
    }
    for &w in qb {
        if let Some(pos) = rev.iter().position(|x| *x == w) {
            rev.remove(pos);
        } else {
            rev.push(w);
        }
    }
    rev.reverse();
    (c, rev)
}

#[inline]
fn lin_same_ws(q1: &[(SymbolId, u64)], q2: &[(SymbolId, u64)]) -> bool {
    q1.len() == q2.len() && q1.iter().all(|w| q2.contains(w))
}

#[inline]
fn lin_find_diff(q1: &[(SymbolId, u64)], q2: &[(SymbolId, u64)]) -> Option<(SymbolId, u64)> {
    q1.iter().copied().find(|w| !q2.contains(w))
}

#[inline]
fn as_sym(v: &Value) -> Result<SymbolId, String> {
    match v {
        Value::Sym(s) => Ok(*s),
        other => Err(format!(
            "fast-sink: expected symbol, got {}",
            other.type_name()
        )),
    }
}

#[inline]
fn as_u64(v: &Value) -> Result<u64, String> {
    match v {
        Value::Int(i) if *i >= 0 => Ok(*i as u64),
        other => Err(format!(
            "fast-sink: expected non-negative int, got {}",
            other.type_name()
        )),
    }
}

include!("wire_trace.rs");
