use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::reader::Sexp;
use super::value::{Interner, OpCode, Proto, SymbolId, UpvalSpec, Value};

pub struct GlobalTable {
    map: HashMap<SymbolId, u16>,
    syms: Vec<SymbolId>,
}

impl GlobalTable {
    pub fn new() -> Self {
        Self {
            map: HashMap::with_capacity(1024),
            syms: Vec::with_capacity(1024),
        }
    }

    pub fn intern(&mut self, sym: SymbolId) -> u16 {
        if let Some(&idx) = self.map.get(&sym) {
            return idx;
        }
        let idx = self.syms.len() as u16;
        self.syms.push(sym);
        self.map.insert(sym, idx);
        idx
    }

    pub fn lookup(&self, sym: SymbolId) -> Option<u16> {
        self.map.get(&sym).copied()
    }

    pub fn len(&self) -> usize {
        self.syms.len()
    }

    pub fn sym_of(&self, idx: u16) -> SymbolId {
        self.syms[idx as usize]
    }
}

pub struct SpecialSyms {
    pub s_define: SymbolId,
    pub s_lambda: SymbolId,
    pub s_let: SymbolId,
    pub s_let_star: SymbolId,
    pub s_if: SymbolId,
    pub s_cond: SymbolId,
    pub s_else: SymbolId,
    pub s_when: SymbolId,
    pub s_unless: SymbolId,
    pub s_and: SymbolId,
    pub s_or: SymbolId,
    pub s_begin: SymbolId,
    pub s_set: SymbolId,
    pub s_quote: SymbolId,
    pub s_guard: SymbolId,

    // Fast builtin opcodes
    pub s_add: SymbolId,
    pub s_sub: SymbolId,
    pub s_mul: SymbolId,
    pub s_lt: SymbolId,
    pub s_le: SymbolId,
    pub s_num_eq: SymbolId,
    pub s_gt: SymbolId,
    pub s_ge: SymbolId,
    pub s_not: SymbolId,
    pub s_null_p: SymbolId,
    pub s_pair_p: SymbolId,
    pub s_eq_p: SymbolId,
    pub s_car: SymbolId,
    pub s_cdr: SymbolId,
    pub s_cons: SymbolId,
    pub s_vec_ref: SymbolId,
    pub s_vec_set: SymbolId,
    pub s_vec_len: SymbolId,
    pub s_ht_ref: SymbolId,
    pub s_ht_set: SymbolId,
    pub s_ht_exists: SymbolId,
    pub s_quotient: SymbolId,
    pub s_remainder: SymbolId,
    pub s_modulo: SymbolId,
    pub s_cadr: SymbolId,
    pub s_caddr: SymbolId,
    pub s_cddr: SymbolId,
    pub s_min: SymbolId,
    pub s_max: SymbolId,
    pub s_odd_p: SymbolId,
    pub s_for_each: SymbolId,
}

impl SpecialSyms {
    pub fn new(interner: &mut Interner) -> Self {
        Self {
            s_define: interner.intern("define"),
            s_lambda: interner.intern("lambda"),
            s_let: interner.intern("let"),
            s_let_star: interner.intern("let*"),
            s_if: interner.intern("if"),
            s_cond: interner.intern("cond"),
            s_else: interner.intern("else"),
            s_when: interner.intern("when"),
            s_unless: interner.intern("unless"),
            s_and: interner.intern("and"),
            s_or: interner.intern("or"),
            s_begin: interner.intern("begin"),
            s_set: interner.intern("set!"),
            s_quote: interner.intern("quote"),
            s_guard: interner.intern("guard"),

            s_add: interner.intern("+"),
            s_sub: interner.intern("-"),
            s_mul: interner.intern("*"),
            s_lt: interner.intern("<"),
            s_le: interner.intern("<="),
            s_num_eq: interner.intern("="),
            s_gt: interner.intern(">"),
            s_ge: interner.intern(">="),
            s_not: interner.intern("not"),
            s_null_p: interner.intern("null?"),
            s_pair_p: interner.intern("pair?"),
            s_eq_p: interner.intern("eq?"),
            s_car: interner.intern("car"),
            s_cdr: interner.intern("cdr"),
            s_cons: interner.intern("cons"),
            s_vec_ref: interner.intern("vector-ref"),
            s_vec_set: interner.intern("vector-set!"),
            s_vec_len: interner.intern("vector-length"),
            s_ht_ref: interner.intern("hash-table-ref"),
            s_ht_set: interner.intern("hash-table-set!"),
            s_ht_exists: interner.intern("hash-table-exists?"),
            s_quotient: interner.intern("quotient"),
            s_remainder: interner.intern("remainder"),
            s_modulo: interner.intern("modulo"),
            s_cadr: interner.intern("cadr"),
            s_caddr: interner.intern("caddr"),
            s_cddr: interner.intern("cddr"),
            s_min: interner.intern("min"),
            s_max: interner.intern("max"),
            s_odd_p: interner.intern("odd?"),
            s_for_each: interner.intern("for-each"),
        }
    }
}

#[derive(Clone)]
struct LocalBinding {
    sym: SymbolId,
    slot: u16,
    boxed: bool,
    depth: u32,
}

#[derive(Clone)]
struct UpvalInfo {
    sym: SymbolId,
    spec: UpvalSpec,
    boxed: bool,
}

#[derive(Clone)]
struct NamedLoop {
    sym: SymbolId,
    slots: Vec<u16>,
    start_ip: u32,
}

struct FnState {
    name: String,
    arity: u16,
    has_rest: bool,
    code: Vec<OpCode>,
    consts: Vec<Value>,
    protos: Vec<Rc<Proto>>,
    locals: Vec<LocalBinding>,
    next_slot: u16,
    max_slots: u16,
    scope_depth: u32,
    upvals: Vec<UpvalInfo>,
    loops: Vec<NamedLoop>,
    mutated: HashSet<SymbolId>,
}

impl FnState {
    fn new(name: String, arity: u16, has_rest: bool, mutated: HashSet<SymbolId>) -> Self {
        Self {
            name,
            arity,
            has_rest,
            code: Vec::new(),
            consts: Vec::new(),
            protos: Vec::new(),
            locals: Vec::new(),
            next_slot: 0,
            max_slots: 0,
            scope_depth: 0,
            upvals: Vec::new(),
            loops: Vec::new(),
            mutated,
        }
    }

    fn alloc_local(&mut self, sym: SymbolId, boxed: bool) -> u16 {
        let slot = self.next_slot;
        self.next_slot += 1;
        if self.next_slot > self.max_slots {
            self.max_slots = self.next_slot;
        }
        self.locals.push(LocalBinding {
            sym,
            slot,
            boxed,
            depth: self.scope_depth,
        });
        slot
    }

    fn begin_scope(&mut self) -> (usize, u16) {
        self.scope_depth += 1;
        (self.locals.len(), self.next_slot)
    }

    fn end_scope(&mut self, saved_locals: usize, saved_next_slot: u16) {
        self.locals.truncate(saved_locals);
        self.next_slot = saved_next_slot;
        self.scope_depth -= 1;
    }

    fn resolve_local(&self, sym: SymbolId) -> Option<(u16, bool)> {
        for b in self.locals.iter().rev() {
            if b.sym == sym {
                return Some((b.slot, b.boxed));
            }
        }
        None
    }

    fn add_const(&mut self, v: Value) -> u16 {
        let idx = self.consts.len() as u16;
        self.consts.push(v);
        idx
    }

    fn emit(&mut self, op: OpCode) -> usize {
        let pos = self.code.len();
        self.code.push(op);
        pos
    }

    fn patch_jump(&mut self, pos: usize) {
        let target = self.code.len() as u32;
        match &mut self.code[pos] {
            OpCode::Jump(t)
            | OpCode::JumpIfFalse(t)
            | OpCode::JumpIfFalseKeep(t)
            | OpCode::JumpIfTrueKeep(t)
            | OpCode::PushHandler(t) => *t = target,
            other => panic!("patch_jump on non-jump opcode: {other:?}"),
        }
    }

    fn finish(self) -> Proto {
        Proto {
            name: self.name,
            arity: self.arity,
            has_rest: self.has_rest,
            n_locals: self.max_slots,
            code: self.code,
            consts: self.consts,
            protos: self.protos,
            upvals: self.upvals.into_iter().map(|u| u.spec).collect(),
        }
    }
}

enum VarLoc {
    Local { slot: u16, boxed: bool },
    Upval { idx: u16, boxed: bool },
    Global(u16),
}

pub struct Compiler<'a> {
    interner: &'a mut Interner,
    globals: &'a mut GlobalTable,
    syms: &'a SpecialSyms,
    fns: Vec<FnState>,
}

impl<'a> Compiler<'a> {
    pub fn compile_top_level(
        forms: &[Sexp],
        name: &str,
        interner: &'a mut Interner,
        globals: &'a mut GlobalTable,
        syms: &'a SpecialSyms,
    ) -> Result<Proto, String> {
        let mut mutated = HashSet::new();
        for f in forms {
            collect_mutated(f, syms, &mut mutated);
        }
        let mut c = Self {
            interner,
            globals,
            syms,
            fns: vec![FnState::new(name.to_string(), 0, false, mutated)],
        };
        if forms.is_empty() {
            c.cur().emit(OpCode::Void);
        } else {
            for (i, form) in forms.iter().enumerate() {
                let is_last = i + 1 == forms.len();
                c.compile_top_form(form, is_last)?;
                if !is_last {
                    c.cur().emit(OpCode::Pop);
                }
            }
        }
        c.cur().emit(OpCode::Return);
        Ok(c.fns.pop().unwrap().finish())
    }

    fn cur(&mut self) -> &mut FnState {
        self.fns.last_mut().unwrap()
    }

    fn resolve_var(&mut self, sym: SymbolId) -> VarLoc {
        let top = self.fns.len() - 1;
        if let Some((slot, boxed)) = self.fns[top].resolve_local(sym) {
            return VarLoc::Local { slot, boxed };
        }
        if let Some((idx, boxed)) = self.resolve_upval(top, sym) {
            return VarLoc::Upval { idx, boxed };
        }
        let gidx = self.globals.intern(sym);
        VarLoc::Global(gidx)
    }

    fn resolve_upval(&mut self, fn_idx: usize, sym: SymbolId) -> Option<(u16, bool)> {
        if fn_idx == 0 {
            return None;
        }
        // Already captured?
        for (i, u) in self.fns[fn_idx].upvals.iter().enumerate() {
            if u.sym == sym {
                return Some((i as u16, u.boxed));
            }
        }
        // Check immediate parent locals
        if let Some((slot, boxed)) = self.fns[fn_idx - 1].resolve_local(sym) {
            let idx = self.fns[fn_idx].upvals.len() as u16;
            self.fns[fn_idx].upvals.push(UpvalInfo {
                sym,
                spec: UpvalSpec {
                    is_local: true,
                    index: slot,
                },
                boxed,
            });
            return Some((idx, boxed));
        }
        // Recurse into parent upvals
        if let Some((parent_up_idx, boxed)) = self.resolve_upval(fn_idx - 1, sym) {
            let idx = self.fns[fn_idx].upvals.len() as u16;
            self.fns[fn_idx].upvals.push(UpvalInfo {
                sym,
                spec: UpvalSpec {
                    is_local: false,
                    index: parent_up_idx,
                },
                boxed,
            });
            return Some((idx, boxed));
        }
        None
    }

    fn is_shadowed(&self, sym: SymbolId) -> bool {
        for f in self.fns.iter().rev() {
            if f.resolve_local(sym).is_some() {
                return true;
            }
        }
        false
    }

    fn compile_top_form(&mut self, form: &Sexp, tail: bool) -> Result<(), String> {
        if let Some(items) = form.to_proper_list() {
            if !items.is_empty() {
                if let Some(head) = items[0].as_sym() {
                    if head == self.syms.s_define {
                        return self.compile_top_define(&items[1..]);
                    }
                    if head == self.syms.s_begin {
                        if items.len() == 1 {
                            self.cur().emit(OpCode::Void);
                            return Ok(());
                        }
                        for (i, sub) in items[1..].iter().enumerate() {
                            let is_last = i + 1 == items.len() - 1;
                            self.compile_top_form(sub, tail && is_last)?;
                            if !is_last {
                                self.cur().emit(OpCode::Pop);
                            }
                        }
                        return Ok(());
                    }
                }
            }
        }
        self.compile_expr(form, tail)
    }

    fn compile_top_define(&mut self, rest: &[&Sexp]) -> Result<(), String> {
        if rest.is_empty() {
            return Err("empty define".to_string());
        }
        match rest[0] {
            Sexp::Sym(name) => {
                if rest.len() < 2 {
                    return Err(format!(
                        "define missing value for {}",
                        self.interner.resolve(*name)
                    ));
                }
                let gidx = self.globals.intern(*name);
                // If docstring + value? Usually (define x val); compile last expr
                self.compile_expr(rest[rest.len() - 1], false)?;
                self.cur().emit(OpCode::SetGlobal(gidx));
                self.cur().emit(OpCode::Void);
                Ok(())
            }
            Sexp::Pair(car, cdr) => {
                let name = car
                    .as_sym()
                    .ok_or_else(|| "define function name must be symbol".to_string())?;
                let gidx = self.globals.intern(name);
                let fname = self.interner.resolve(name).to_string();
                let (params, rest_param) = parse_param_list(cdr)?;
                let body = &rest[1..];
                self.compile_lambda_proto(fname, &params, rest_param, body)?;
                self.cur().emit(OpCode::SetGlobal(gidx));
                self.cur().emit(OpCode::Void);
                Ok(())
            }
            _ => Err("invalid define target".to_string()),
        }
    }

    fn compile_lambda_proto(
        &mut self,
        name: String,
        params: &[SymbolId],
        rest_param: Option<SymbolId>,
        body: &[&Sexp],
    ) -> Result<(), String> {
        let mut mutated = HashSet::new();
        for b in body {
            collect_mutated(b, self.syms, &mut mutated);
        }
        let arity = params.len() as u16;
        let has_rest = rest_param.is_some();
        self.fns.push(FnState::new(name, arity, has_rest, mutated));

        // Allocate parameter slots 0..arity (+ rest slot if has_rest)
        let mut param_slots = Vec::with_capacity(params.len() + usize::from(has_rest));
        for &p in params {
            let boxed = self.cur().mutated.contains(&p);
            let slot = self.cur().alloc_local(p, boxed);
            param_slots.push((slot, boxed));
        }
        if let Some(rp) = rest_param {
            let boxed = self.cur().mutated.contains(&rp);
            let slot = self.cur().alloc_local(rp, boxed);
            param_slots.push((slot, boxed));
        }
        for (slot, boxed) in param_slots {
            if boxed {
                self.cur().emit(OpCode::BoxLocal(slot));
            }
        }

        self.compile_body(body, true)?;
        self.cur().emit(OpCode::Return);

        let proto = Rc::new(self.fns.pop().unwrap().finish());
        let p_idx = self.cur().protos.len() as u16;
        self.cur().protos.push(proto);
        self.cur().emit(OpCode::MakeClosure(p_idx));
        Ok(())
    }

    fn compile_body(&mut self, mut body: &[&Sexp], tail: bool) -> Result<(), String> {
        if body.is_empty() {
            self.cur().emit(OpCode::Void);
            return Ok(());
        }
        // Skip leading docstring if followed by more forms
        if body.len() >= 2 && matches!(body[0], Sexp::Str(_)) {
            body = &body[1..];
        }

        // Collect leading internal defines
        let mut defs: Vec<(&Sexp, Vec<&Sexp>)> = Vec::new();
        let mut idx = 0;
        while idx < body.len() {
            if let Some(items) = body[idx].to_proper_list() {
                if !items.is_empty() && items[0].as_sym() == Some(self.syms.s_define) {
                    defs.push((items[1], items[2..].to_vec()));
                    idx += 1;
                    continue;
                }
            }
            break;
        }

        if !defs.is_empty() {
            let (saved_l, saved_s) = self.cur().begin_scope();
            let mut def_slots: Vec<(u16, SymbolId, Option<(Vec<SymbolId>, Option<SymbolId>)>, Vec<&Sexp>)> =
                Vec::with_capacity(defs.len());
            // First pass: allocate boxed slots for all internal defines (supports mutual recursion)
            for (lhs, rhs) in defs {
                match lhs {
                    Sexp::Sym(sym) => {
                        let slot = self.cur().alloc_local(*sym, true);
                        self.cur().emit(OpCode::Void);
                        self.cur().emit(OpCode::SetLocal(slot));
                        self.cur().emit(OpCode::BoxLocal(slot));
                        def_slots.push((slot, *sym, None, rhs));
                    }
                    Sexp::Pair(car, cdr) => {
                        let sym = car
                            .as_sym()
                            .ok_or_else(|| "internal define fn name must be symbol".to_string())?;
                        let (params, rest_p) = parse_param_list(cdr)?;
                        let slot = self.cur().alloc_local(sym, true);
                        self.cur().emit(OpCode::Void);
                        self.cur().emit(OpCode::SetLocal(slot));
                        self.cur().emit(OpCode::BoxLocal(slot));
                        def_slots.push((slot, sym, Some((params, rest_p)), rhs));
                    }
                    _ => return Err("invalid internal define".to_string()),
                }
            }
            // Second pass: compile RHS and store into boxed slots
            for (slot, sym, fn_sig, rhs) in def_slots {
                if let Some((params, rest_p)) = fn_sig {
                    let fname = self.interner.resolve(sym).to_string();
                    self.compile_lambda_proto(fname, &params, rest_p, &rhs)?;
                } else {
                    if rhs.is_empty() {
                        return Err("internal define missing value".to_string());
                    }
                    self.compile_expr(rhs[rhs.len() - 1], false)?;
                }
                self.cur().emit(OpCode::SetLocalBoxed(slot));
            }
            let remaining = &body[idx..];
            if remaining.is_empty() {
                self.cur().emit(OpCode::Void);
            } else {
                for (i, expr) in remaining.iter().enumerate() {
                    let is_last = i + 1 == remaining.len();
                    self.compile_expr(expr, tail && is_last)?;
                    if !is_last {
                        self.cur().emit(OpCode::Pop);
                    }
                }
            }
            self.cur().end_scope(saved_l, saved_s);
            return Ok(());
        }

        for (i, expr) in body.iter().enumerate() {
            let is_last = i + 1 == body.len();
            self.compile_expr(expr, tail && is_last)?;
            if !is_last {
                self.cur().emit(OpCode::Pop);
            }
        }
        Ok(())
    }

    fn compile_expr(&mut self, expr: &Sexp, tail: bool) -> Result<(), String> {
        match expr {
            Sexp::Nil => {
                self.cur().emit(OpCode::Nil);
                Ok(())
            }
            Sexp::Bool(true) => {
                self.cur().emit(OpCode::True);
                Ok(())
            }
            Sexp::Bool(false) => {
                self.cur().emit(OpCode::False);
                Ok(())
            }
            Sexp::Int(n) => {
                if *n >= i32::MIN as i64 && *n <= i32::MAX as i64 {
                    self.cur().emit(OpCode::Int(*n as i32));
                } else {
                    let c = self.cur().add_const(Value::Int(*n));
                    self.cur().emit(OpCode::Const(c));
                }
                Ok(())
            }
            Sexp::BigInt(b) => {
                let c = self.cur().add_const(b.clone().into_value());
                self.cur().emit(OpCode::Const(c));
                Ok(())
            }
            Sexp::Float(f) => {
                let c = self.cur().add_const(Value::Float(*f));
                self.cur().emit(OpCode::Const(c));
                Ok(())
            }
            Sexp::Str(s) => {
                let c = self.cur().add_const(Value::Str(Rc::new(s.clone())));
                self.cur().emit(OpCode::Const(c));
                Ok(())
            }
            Sexp::Char(ch) => {
                let c = self.cur().add_const(Value::Char(*ch));
                self.cur().emit(OpCode::Const(c));
                Ok(())
            }
            Sexp::Vec(_) => {
                let c = self.cur().add_const(expr.to_value());
                self.cur().emit(OpCode::Const(c));
                Ok(())
            }
            Sexp::Sym(sym) => {
                match self.resolve_var(*sym) {
                    VarLoc::Local { slot, boxed } => {
                        self.cur().emit(if boxed {
                            OpCode::GetLocalBoxed(slot)
                        } else {
                            OpCode::GetLocal(slot)
                        });
                    }
                    VarLoc::Upval { idx, boxed } => {
                        self.cur().emit(if boxed {
                            OpCode::GetUpvalBoxed(idx)
                        } else {
                            OpCode::GetUpval(idx)
                        });
                    }
                    VarLoc::Global(gidx) => {
                        self.cur().emit(OpCode::GetGlobal(gidx));
                    }
                }
                Ok(())
            }
            Sexp::Pair(_, _) => {
                let items = expr
                    .to_proper_list()
                    .ok_or_else(|| "cannot evaluate improper list".to_string())?;
                if items.is_empty() {
                    self.cur().emit(OpCode::Nil);
                    return Ok(());
                }
                if let Some(head) = items[0].as_sym() {
                    if head == self.syms.s_quote {
                        if items.len() != 2 {
                            return Err("quote expects 1 argument".to_string());
                        }
                        let v = items[1].to_value();
                        match v {
                            Value::Nil => {
                                self.cur().emit(OpCode::Nil);
                            }
                            Value::Bool(true) => {
                                self.cur().emit(OpCode::True);
                            }
                            Value::Bool(false) => {
                                self.cur().emit(OpCode::False);
                            }
                            other => {
                                let c = self.cur().add_const(other);
                                self.cur().emit(OpCode::Const(c));
                            }
                        }
                        return Ok(());
                    }
                    if head == self.syms.s_if {
                        return self.compile_if(&items[1..], tail);
                    }
                    if head == self.syms.s_cond {
                        return self.compile_cond(&items[1..], tail);
                    }
                    if head == self.syms.s_when {
                        return self.compile_when(&items[1..], tail);
                    }
                    if head == self.syms.s_unless {
                        return self.compile_unless(&items[1..], tail);
                    }
                    if head == self.syms.s_and {
                        return self.compile_and(&items[1..], tail);
                    }
                    if head == self.syms.s_or {
                        return self.compile_or(&items[1..], tail);
                    }
                    if head == self.syms.s_begin {
                        return self.compile_body(&items[1..], tail);
                    }
                    if head == self.syms.s_let {
                        return self.compile_let(&items[1..], tail);
                    }
                    if head == self.syms.s_let_star {
                        return self.compile_let_star(&items[1..], tail);
                    }
                    if head == self.syms.s_lambda {
                        if items.len() < 2 {
                            return Err("lambda requires param list".to_string());
                        }
                        let (params, rest_p) = parse_param_list(items[1])?;
                        return self.compile_lambda_proto(
                            "<lambda>".to_string(),
                            &params,
                            rest_p,
                            &items[2..],
                        );
                    }
                    if head == self.syms.s_set {
                        if items.len() != 3 {
                            return Err("set! expects 2 arguments".to_string());
                        }
                        let sym = items[1]
                            .as_sym()
                            .ok_or_else(|| "set! target must be symbol".to_string())?;
                        self.compile_expr(items[2], false)?;
                        match self.resolve_var(sym) {
                            VarLoc::Local { slot, boxed } => {
                                self.cur().emit(if boxed {
                                    OpCode::SetLocalBoxed(slot)
                                } else {
                                    OpCode::SetLocal(slot)
                                });
                            }
                            VarLoc::Upval { idx, boxed } => {
                                if !boxed {
                                    return Err(format!(
                                        "internal compiler error: set! on unboxed upval {}",
                                        self.interner.resolve(sym)
                                    ));
                                }
                                self.cur().emit(OpCode::SetUpvalBoxed(idx));
                            }
                            VarLoc::Global(gidx) => {
                                self.cur().emit(OpCode::SetGlobal(gidx));
                            }
                        }
                        self.cur().emit(OpCode::Void);
                        return Ok(());
                    }
                    if head == self.syms.s_guard {
                        return self.compile_guard(&items[1..], tail);
                    }
                    if head == self.syms.s_define {
                        return self.compile_top_define(&items[1..]);
                    }

                    // Check active optimized named-let loop jump!
                    let args = &items[1..];
                    if tail {
                        let loop_match = self
                            .cur()
                            .loops
                            .iter()
                            .rev()
                            .find(|lp| lp.sym == head)
                            .cloned();
                        if let Some(lp) = loop_match {
                            if args.len() == lp.slots.len() {
                                for arg in args {
                                    self.compile_expr(arg, false)?;
                                }
                                for &slot in lp.slots.iter().rev() {
                                    self.cur().emit(OpCode::SetLocal(slot));
                                }
                                self.cur().emit(OpCode::Jump(lp.start_ip));
                                return Ok(());
                            }
                        }
                    }

                    // Specialized fast opcodes for unshadowed hot builtins
                    if !self.is_shadowed(head) {
                        if self.try_compile_fast_op(head, args)? {
                            return Ok(());
                        }
                        let gidx = self.globals.intern(head);
                        for arg in args {
                            self.compile_expr(arg, false)?;
                        }
                        let argc = args.len() as u16;
                        if tail && self.cur().loops.is_empty() {
                            self.cur().emit(OpCode::TailCallGlobal(gidx, argc));
                        } else {
                            self.cur().emit(OpCode::CallGlobal(gidx, argc));
                        }
                        return Ok(());
                    }
                }

                // General function call
                self.compile_expr(items[0], false)?;
                let args = &items[1..];
                for arg in args {
                    self.compile_expr(arg, false)?;
                }
                let argc = args.len() as u16;
                if tail && self.cur().loops.is_empty() {
                    self.cur().emit(OpCode::TailCall(argc));
                } else {
                    self.cur().emit(OpCode::Call(argc));
                }
                Ok(())
            }
        }
    }

    fn try_compile_fast_op(&mut self, head: SymbolId, args: &[&Sexp]) -> Result<bool, String> {
        let s = self.syms;
        // Inline (for-each (lambda (x) body...) lst) into a zero-closure bytecode loop!
        if head == s.s_for_each && args.len() == 2 {
            if let Some(lam) = args[0].to_proper_list() {
                if lam.len() >= 3 && lam[0].as_sym() == Some(s.s_lambda) {
                    if let Ok((params, None)) = parse_param_list(lam[1]) {
                        if params.len() == 1 {
                            let param = params[0];
                            let body = &lam[2..];
                            let has_closure_or_mut = body
                                .iter()
                                .any(|e| expr_has_closure_or_set(e, param, s));
                            if !has_closure_or_mut && !self.cur().mutated.contains(&param) {
                                // Compile list expression
                                self.compile_expr(args[1], false)?;
                                let (saved_l, saved_s) = self.cur().begin_scope();
                                let cur_sym = self.interner.intern("__fe_cur");
                                let cur_slot = self.cur().alloc_local(cur_sym, false);
                                let x_slot = self.cur().alloc_local(param, false);
                                self.cur().emit(OpCode::SetLocal(cur_slot));
                                let loop_start = self.cur().code.len() as u32;
                                self.cur().emit(OpCode::GetLocal(cur_slot));
                                self.cur().emit(OpCode::PairP);
                                let jf = self.cur().emit(OpCode::JumpIfFalse(0));
                                self.cur().emit(OpCode::GetLocal(cur_slot));
                                self.cur().emit(OpCode::Car);
                                self.cur().emit(OpCode::SetLocal(x_slot));
                                self.compile_body(body, false)?;
                                self.cur().emit(OpCode::Pop);
                                self.cur().emit(OpCode::GetLocal(cur_slot));
                                self.cur().emit(OpCode::Cdr);
                                self.cur().emit(OpCode::SetLocal(cur_slot));
                                self.cur().emit(OpCode::Jump(loop_start));
                                self.cur().patch_jump(jf);
                                self.cur().emit(OpCode::Void);
                                self.cur().end_scope(saved_l, saved_s);
                                return Ok(true);
                            }
                        }
                    }
                }
            }
        }
        if args.len() == 2 {
            if head == s.s_add {
                if matches!(args[1], Sexp::Int(1)) {
                    self.compile_expr(args[0], false)?;
                    self.cur().emit(OpCode::Add1);
                    return Ok(true);
                }
                if matches!(args[0], Sexp::Int(1)) {
                    self.compile_expr(args[1], false)?;
                    self.cur().emit(OpCode::Add1);
                    return Ok(true);
                }
                self.compile_expr(args[0], false)?;
                self.compile_expr(args[1], false)?;
                self.cur().emit(OpCode::Add2);
                return Ok(true);
            }
            if head == s.s_sub {
                if matches!(args[1], Sexp::Int(1)) {
                    self.compile_expr(args[0], false)?;
                    self.cur().emit(OpCode::Sub1);
                    return Ok(true);
                }
                self.compile_expr(args[0], false)?;
                self.compile_expr(args[1], false)?;
                self.cur().emit(OpCode::Sub2);
                return Ok(true);
            }
            let op = if head == s.s_mul {
                Some(OpCode::Mul2)
            } else if head == s.s_lt {
                Some(OpCode::Lt2)
            } else if head == s.s_le {
                Some(OpCode::Le2)
            } else if head == s.s_num_eq {
                Some(OpCode::NumEq2)
            } else if head == s.s_gt {
                Some(OpCode::Gt2)
            } else if head == s.s_ge {
                Some(OpCode::Ge2)
            } else if head == s.s_eq_p {
                Some(OpCode::EqP)
            } else if head == s.s_cons {
                Some(OpCode::Cons)
            } else if head == s.s_vec_ref {
                Some(OpCode::VecRef)
            } else if head == s.s_ht_ref {
                Some(OpCode::HashRef2)
            } else if head == s.s_ht_exists {
                Some(OpCode::HashExists)
            } else if head == s.s_quotient {
                Some(OpCode::Quotient2)
            } else if head == s.s_remainder {
                Some(OpCode::Remainder2)
            } else if head == s.s_modulo {
                Some(OpCode::Modulo2)
            } else if head == s.s_min {
                Some(OpCode::Min2)
            } else if head == s.s_max {
                Some(OpCode::Max2)
            } else {
                None
            };
            if let Some(op) = op {
                self.compile_expr(args[0], false)?;
                self.compile_expr(args[1], false)?;
                self.cur().emit(op);
                return Ok(true);
            }
        } else if args.len() == 1 {
            let op = if head == s.s_not {
                Some(OpCode::Not)
            } else if head == s.s_null_p {
                Some(OpCode::NullP)
            } else if head == s.s_pair_p {
                Some(OpCode::PairP)
            } else if head == s.s_car {
                Some(OpCode::Car)
            } else if head == s.s_cdr {
                Some(OpCode::Cdr)
            } else if head == s.s_cadr {
                Some(OpCode::Cadr)
            } else if head == s.s_caddr {
                Some(OpCode::Caddr)
            } else if head == s.s_cddr {
                Some(OpCode::Cddr)
            } else if head == s.s_vec_len {
                Some(OpCode::VecLen)
            } else if head == s.s_odd_p {
                Some(OpCode::OddP)
            } else {
                None
            };
            if let Some(op) = op {
                self.compile_expr(args[0], false)?;
                self.cur().emit(op);
                return Ok(true);
            }
        } else if args.len() == 3 {
            let op = if head == s.s_vec_set {
                Some(OpCode::VecSet)
            } else if head == s.s_ht_set {
                Some(OpCode::HashSet)
            } else {
                None
            };
            if let Some(op) = op {
                self.compile_expr(args[0], false)?;
                self.compile_expr(args[1], false)?;
                self.compile_expr(args[2], false)?;
                self.cur().emit(op);
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn compile_if(&mut self, args: &[&Sexp], tail: bool) -> Result<(), String> {
        if args.len() < 2 || args.len() > 3 {
            return Err(format!("if expects 2 or 3 args, got {}", args.len()));
        }
        self.compile_expr(args[0], false)?;
        let jf = self.cur().emit(OpCode::JumpIfFalse(0));
        self.compile_expr(args[1], tail)?;
        let je = self.cur().emit(OpCode::Jump(0));
        self.cur().patch_jump(jf);
        if args.len() == 3 {
            self.compile_expr(args[2], tail)?;
        } else {
            self.cur().emit(OpCode::Void);
        }
        self.cur().patch_jump(je);
        Ok(())
    }

    fn compile_cond(&mut self, clauses: &[&Sexp], tail: bool) -> Result<(), String> {
        if clauses.is_empty() {
            self.cur().emit(OpCode::Void);
            return Ok(());
        }
        let mut end_jumps = Vec::new();
        let mut has_else = false;
        for clause in clauses {
            let parts = clause
                .to_proper_list()
                .ok_or_else(|| "cond clause must be proper list".to_string())?;
            if parts.is_empty() {
                return Err("empty cond clause".to_string());
            }
            if parts[0].as_sym() == Some(self.syms.s_else) {
                self.compile_body(&parts[1..], tail)?;
                has_else = true;
                break;
            }
            if parts.len() == 1 {
                self.compile_expr(parts[0], false)?;
                let jt = self.cur().emit(OpCode::JumpIfTrueKeep(0));
                end_jumps.push(jt);
                self.cur().emit(OpCode::Pop);
            } else {
                self.compile_expr(parts[0], false)?;
                let jf = self.cur().emit(OpCode::JumpIfFalse(0));
                self.compile_body(&parts[1..], tail)?;
                let je = self.cur().emit(OpCode::Jump(0));
                end_jumps.push(je);
                self.cur().patch_jump(jf);
            }
        }
        if !has_else {
            self.cur().emit(OpCode::Void);
        }
        for j in end_jumps {
            self.cur().patch_jump(j);
        }
        Ok(())
    }

    fn compile_when(&mut self, args: &[&Sexp], tail: bool) -> Result<(), String> {
        if args.is_empty() {
            return Err("when expects test".to_string());
        }
        self.compile_expr(args[0], false)?;
        let jf = self.cur().emit(OpCode::JumpIfFalse(0));
        self.compile_body(&args[1..], tail)?;
        let je = self.cur().emit(OpCode::Jump(0));
        self.cur().patch_jump(jf);
        self.cur().emit(OpCode::Void);
        self.cur().patch_jump(je);
        Ok(())
    }

    fn compile_unless(&mut self, args: &[&Sexp], tail: bool) -> Result<(), String> {
        if args.is_empty() {
            return Err("unless expects test".to_string());
        }
        self.compile_expr(args[0], false)?;
        let jf = self.cur().emit(OpCode::JumpIfFalse(0));
        self.cur().emit(OpCode::Void);
        let je = self.cur().emit(OpCode::Jump(0));
        self.cur().patch_jump(jf);
        self.compile_body(&args[1..], tail)?;
        self.cur().patch_jump(je);
        Ok(())
    }

    fn compile_and(&mut self, args: &[&Sexp], tail: bool) -> Result<(), String> {
        if args.is_empty() {
            self.cur().emit(OpCode::True);
            return Ok(());
        }
        if args.len() == 1 {
            return self.compile_expr(args[0], tail);
        }
        let mut jumps = Vec::with_capacity(args.len() - 1);
        for &arg in &args[..args.len() - 1] {
            self.compile_expr(arg, false)?;
            jumps.push(self.cur().emit(OpCode::JumpIfFalseKeep(0)));
            self.cur().emit(OpCode::Pop);
        }
        self.compile_expr(args[args.len() - 1], tail)?;
        for j in jumps {
            self.cur().patch_jump(j);
        }
        Ok(())
    }

    fn compile_or(&mut self, args: &[&Sexp], tail: bool) -> Result<(), String> {
        if args.is_empty() {
            self.cur().emit(OpCode::False);
            return Ok(());
        }
        if args.len() == 1 {
            return self.compile_expr(args[0], tail);
        }
        let mut jumps = Vec::with_capacity(args.len() - 1);
        for &arg in &args[..args.len() - 1] {
            self.compile_expr(arg, false)?;
            jumps.push(self.cur().emit(OpCode::JumpIfTrueKeep(0)));
            self.cur().emit(OpCode::Pop);
        }
        self.compile_expr(args[args.len() - 1], tail)?;
        for j in jumps {
            self.cur().patch_jump(j);
        }
        Ok(())
    }

    fn compile_let(&mut self, args: &[&Sexp], tail: bool) -> Result<(), String> {
        if args.len() < 2 {
            return Err("let requires bindings and body".to_string());
        }
        // Check for named-let: (let name ((v e) ...) body...)
        if let Some(loop_name) = args[0].as_sym() {
            if args.len() < 3 {
                return Err("named let requires bindings and body".to_string());
            }
            let bindings = parse_let_bindings(args[1])?;
            let body = &args[2..];

            // Fast path: self-tail-only named-let compiled to zero-allocation jump loop!
            let var_syms: Vec<SymbolId> = bindings.iter().map(|(s, _)| *s).collect();
            let none_mutated = var_syms.iter().all(|s| !self.cur().mutated.contains(s))
                && !self.cur().mutated.contains(&loop_name);
            if none_mutated
                && can_optimize_named_let(loop_name, bindings.len(), body, self.syms)
            {
                // Evaluate all init expressions BEFORE creating bindings
                for (_, init) in &bindings {
                    self.compile_expr(init, false)?;
                }
                let (saved_l, saved_s) = self.cur().begin_scope();
                let mut slots = Vec::with_capacity(bindings.len());
                for &(sym, _) in &bindings {
                    slots.push(self.cur().alloc_local(sym, false));
                }
                for &slot in slots.iter().rev() {
                    self.cur().emit(OpCode::SetLocal(slot));
                }
                let start_ip = self.cur().code.len() as u32;
                self.cur().loops.push(NamedLoop {
                    sym: loop_name,
                    slots,
                    start_ip,
                });
                // Note: inside the loop body, `tail = true` for loop-tail recognition;
                // non-loop tail calls inside a loop use `Call` because `loops` is non-empty!
                self.compile_body(body, true)?;
                self.cur().loops.pop();
                self.cur().end_scope(saved_l, saved_s);
                return Ok(());
            }

            // General named-let: allocate boxed local for loop_name, create closure, invoke!
            let (saved_l, saved_s) = self.cur().begin_scope();
            let fn_slot = self.cur().alloc_local(loop_name, true);
            self.cur().emit(OpCode::Void);
            self.cur().emit(OpCode::SetLocal(fn_slot));
            self.cur().emit(OpCode::BoxLocal(fn_slot));

            let fname = self.interner.resolve(loop_name).to_string();
            self.compile_lambda_proto(fname, &var_syms, None, body)?;
            self.cur().emit(OpCode::SetLocalBoxed(fn_slot));

            self.cur().emit(OpCode::GetLocalBoxed(fn_slot));
            for (_, init) in &bindings {
                self.compile_expr(init, false)?;
            }
            let argc = bindings.len() as u16;
            if tail && self.cur().loops.is_empty() {
                self.cur().emit(OpCode::TailCall(argc));
            } else {
                self.cur().emit(OpCode::Call(argc));
            }
            self.cur().end_scope(saved_l, saved_s);
            return Ok(());
        }

        // Plain let
        let bindings = parse_let_bindings(args[0])?;
        for (_, init) in &bindings {
            self.compile_expr(init, false)?;
        }
        let (saved_l, saved_s) = self.cur().begin_scope();
        let mut slots = Vec::with_capacity(bindings.len());
        for &(sym, _) in &bindings {
            let boxed = self.cur().mutated.contains(&sym);
            let slot = self.cur().alloc_local(sym, boxed);
            slots.push((slot, boxed));
        }
        for &(slot, boxed) in slots.iter().rev() {
            self.cur().emit(OpCode::SetLocal(slot));
            if boxed {
                self.cur().emit(OpCode::BoxLocal(slot));
            }
        }
        self.compile_body(&args[1..], tail)?;
        self.cur().end_scope(saved_l, saved_s);
        Ok(())
    }

    fn compile_let_star(&mut self, args: &[&Sexp], tail: bool) -> Result<(), String> {
        if args.len() < 2 {
            return Err("let* requires bindings and body".to_string());
        }
        let bindings = parse_let_bindings(args[0])?;
        let (saved_l, saved_s) = self.cur().begin_scope();
        for (sym, init) in bindings {
            self.compile_expr(init, false)?;
            let boxed = self.cur().mutated.contains(&sym);
            let slot = self.cur().alloc_local(sym, boxed);
            self.cur().emit(OpCode::SetLocal(slot));
            if boxed {
                self.cur().emit(OpCode::BoxLocal(slot));
            }
        }
        self.compile_body(&args[1..], tail)?;
        self.cur().end_scope(saved_l, saved_s);
        Ok(())
    }

    fn compile_guard(&mut self, args: &[&Sexp], tail: bool) -> Result<(), String> {
        if args.len() < 2 {
            return Err("guard requires (var clauses...) and body".to_string());
        }
        let spec = args[0]
            .to_proper_list()
            .ok_or_else(|| "guard spec must be proper list".to_string())?;
        if spec.is_empty() {
            return Err("guard spec missing error variable".to_string());
        }
        let err_var = spec[0]
            .as_sym()
            .ok_or_else(|| "guard error variable must be symbol".to_string())?;
        let clauses = &spec[1..];
        let body = &args[1..];

        let push_h = self.cur().emit(OpCode::PushHandler(0));
        // Body runs non-tail so PopHandler executes after it returns!
        self.compile_body(body, false)?;
        self.cur().emit(OpCode::PopHandler);
        let jump_end = self.cur().emit(OpCode::Jump(0));

        // Catch target: error value is on top of stack
        self.cur().patch_jump(push_h);
        let (saved_l, saved_s) = self.cur().begin_scope();
        let boxed = self.cur().mutated.contains(&err_var);
        let err_slot = self.cur().alloc_local(err_var, boxed);
        self.cur().emit(OpCode::SetLocal(err_slot));
        if boxed {
            self.cur().emit(OpCode::BoxLocal(err_slot));
        }

        // Compile clauses; if none match, reraise!
        let mut clause_end_jumps = Vec::new();
        let mut has_else = false;
        for clause in clauses {
            let parts = clause
                .to_proper_list()
                .ok_or_else(|| "guard clause must be proper list".to_string())?;
            if parts.is_empty() {
                return Err("empty guard clause".to_string());
            }
            if parts[0].as_sym() == Some(self.syms.s_else) {
                self.compile_body(&parts[1..], tail)?;
                has_else = true;
                break;
            }
            self.compile_expr(parts[0], false)?;
            let jf = self.cur().emit(OpCode::JumpIfFalse(0));
            if parts.len() == 1 {
                self.cur().emit(OpCode::True);
            } else {
                self.compile_body(&parts[1..], tail)?;
            }
            clause_end_jumps.push(self.cur().emit(OpCode::Jump(0)));
            self.cur().patch_jump(jf);
        }
        if !has_else {
            self.cur().emit(if boxed {
                OpCode::GetLocalBoxed(err_slot)
            } else {
                OpCode::GetLocal(err_slot)
            });
            self.cur().emit(OpCode::Reraise);
        }
        for j in clause_end_jumps {
            self.cur().patch_jump(j);
        }
        self.cur().end_scope(saved_l, saved_s);
        self.cur().patch_jump(jump_end);
        Ok(())
    }
}

fn parse_param_list(mut sexp: &Sexp) -> Result<(Vec<SymbolId>, Option<SymbolId>), String> {
    let mut params = Vec::new();
    loop {
        match sexp {
            Sexp::Nil => return Ok((params, None)),
            Sexp::Sym(sym) => return Ok((params, Some(*sym))),
            Sexp::Pair(car, cdr) => {
                let sym = car
                    .as_sym()
                    .ok_or_else(|| "parameter must be a symbol".to_string())?;
                params.push(sym);
                sexp = cdr;
            }
            _ => return Err("invalid parameter list".to_string()),
        }
    }
}

fn parse_let_bindings<'a>(sexp: &'a Sexp) -> Result<Vec<(SymbolId, &'a Sexp)>, String> {
    let list = sexp
        .to_proper_list()
        .ok_or_else(|| "let bindings must be proper list".to_string())?;
    let mut out = Vec::with_capacity(list.len());
    for item in list {
        let pair = item
            .to_proper_list()
            .ok_or_else(|| "let binding must be (var expr)".to_string())?;
        if pair.len() != 2 {
            return Err("let binding must have length 2".to_string());
        }
        let sym = pair[0]
            .as_sym()
            .ok_or_else(|| "let binding name must be symbol".to_string())?;
        out.push((sym, pair[1]));
    }
    Ok(out)
}

fn collect_mutated(expr: &Sexp, syms: &SpecialSyms, out: &mut HashSet<SymbolId>) {
    let Some(items) = expr.to_proper_list() else {
        return;
    };
    if items.is_empty() {
        return;
    }
    if let Some(head) = items[0].as_sym() {
        if head == syms.s_quote {
            return;
        }
        if head == syms.s_set && items.len() == 3 {
            if let Some(target) = items[1].as_sym() {
                out.insert(target);
            }
            collect_mutated(items[2], syms, out);
            return;
        }
    }
    for item in items {
        collect_mutated(item, syms, out);
    }
}

/// Returns true iff `loop_name` is ONLY called in tail position of `body` with exact arity `arity`,
/// never appears as a value, and `body` contains no closures (`lambda` / internal fn `define` / `guard`)
/// that could capture per-iteration loop variables.
fn can_optimize_named_let(
    loop_name: SymbolId,
    arity: usize,
    body: &[&Sexp],
    syms: &SpecialSyms,
) -> bool {
    if body.is_empty() {
        return false;
    }
    for (i, expr) in body.iter().enumerate() {
        let is_last = i + 1 == body.len();
        if !check_loop_expr(loop_name, arity, expr, is_last, syms) {
            return false;
        }
    }
    true
}

fn check_loop_expr(
    loop_name: SymbolId,
    arity: usize,
    expr: &Sexp,
    tail: bool,
    syms: &SpecialSyms,
) -> bool {
    match expr {
        Sexp::Sym(s) => *s != loop_name,
        Sexp::Pair(_, _) => {
            let Some(items) = expr.to_proper_list() else {
                return false;
            };
            if items.is_empty() {
                return true;
            }
            if let Some(head) = items[0].as_sym() {
                if head == syms.s_quote {
                    return true;
                }
                // Inlineable (for-each (lambda (x) body...) lst) produces no closure!
                if head == syms.s_for_each && items.len() == 3 {
                    if let Some(lam) = items[1].to_proper_list() {
                        if lam.len() >= 3 && lam[0].as_sym() == Some(syms.s_lambda) {
                            if let Ok((params, None)) = parse_param_list(lam[1]) {
                                if params.len() == 1 && params[0] != loop_name {
                                    let param = params[0];
                                    let body = &lam[2..];
                                    if !body
                                        .iter()
                                        .any(|e| expr_has_closure_or_set(e, param, syms))
                                    {
                                        return check_loop_expr(loop_name, arity, items[2], false, syms)
                                            && check_loop_body(loop_name, arity, body, false, syms);
                                    }
                                }
                            }
                        }
                    }
                }
                // Disallow closures, internal defines, or guard inside an optimized jump loop
                // (preserves fresh-per-iteration binding semantics & handler nesting!)
                if head == syms.s_lambda || head == syms.s_define || head == syms.s_guard {
                    return false;
                }
                if head == loop_name {
                    if !tail || items.len() - 1 != arity {
                        return false;
                    }
                    return items[1..]
                        .iter()
                        .all(|a| check_loop_expr(loop_name, arity, a, false, syms));
                }
                if head == syms.s_if {
                    if items.len() < 3 || items.len() > 4 {
                        return false;
                    }
                    if !check_loop_expr(loop_name, arity, items[1], false, syms) {
                        return false;
                    }
                    if !check_loop_expr(loop_name, arity, items[2], tail, syms) {
                        return false;
                    }
                    if items.len() == 4
                        && !check_loop_expr(loop_name, arity, items[3], tail, syms)
                    {
                        return false;
                    }
                    return true;
                }
                if head == syms.s_begin {
                    return check_loop_body(loop_name, arity, &items[1..], tail, syms);
                }
                if head == syms.s_when || head == syms.s_unless {
                    if items.len() < 2 {
                        return false;
                    }
                    if !check_loop_expr(loop_name, arity, items[1], false, syms) {
                        return false;
                    }
                    return check_loop_body(loop_name, arity, &items[2..], tail, syms);
                }
                if head == syms.s_cond {
                    for cl in &items[1..] {
                        let Some(parts) = cl.to_proper_list() else {
                            return false;
                        };
                        if parts.is_empty() {
                            return false;
                        }
                        if parts[0].as_sym() == Some(syms.s_else) {
                            if !check_loop_body(loop_name, arity, &parts[1..], tail, syms) {
                                return false;
                            }
                        } else if parts.len() == 1 {
                            if !check_loop_expr(loop_name, arity, parts[0], false, syms) {
                                return false;
                            }
                        } else {
                            if !check_loop_expr(loop_name, arity, parts[0], false, syms) {
                                return false;
                            }
                            if !check_loop_body(loop_name, arity, &parts[1..], tail, syms) {
                                return false;
                            }
                        }
                    }
                    return true;
                }
                if head == syms.s_and || head == syms.s_or {
                    return check_loop_body(loop_name, arity, &items[1..], tail, syms);
                }
                if head == syms.s_let {
                    if items.len() < 3 {
                        return false;
                    }
                    // Nested named-let: bail out conservatively if it shadows loop_name or calls loop_name
                    if let Some(inner_name) = items[1].as_sym() {
                        if inner_name == loop_name || items.len() < 4 {
                            return false;
                        }
                        let Ok(bindings) = parse_let_bindings(items[2]) else {
                            return false;
                        };
                        if bindings.iter().any(|(s, _)| *s == loop_name) {
                            return false;
                        }
                        if !bindings
                            .iter()
                            .all(|(_, e)| check_loop_expr(loop_name, arity, e, false, syms))
                        {
                            return false;
                        }
                        // Inner named-let: conservatively disallow jumping to outer loop from inside inner named-let
                        return check_loop_body(loop_name, arity, &items[3..], false, syms);
                    }
                    let Ok(bindings) = parse_let_bindings(items[1]) else {
                        return false;
                    };
                    if bindings.iter().any(|(s, _)| *s == loop_name) {
                        return false;
                    }
                    if !bindings
                        .iter()
                        .all(|(_, e)| check_loop_expr(loop_name, arity, e, false, syms))
                    {
                        return false;
                    }
                    return check_loop_body(loop_name, arity, &items[2..], tail, syms);
                }
                if head == syms.s_let_star {
                    if items.len() < 3 {
                        return false;
                    }
                    let Ok(bindings) = parse_let_bindings(items[1]) else {
                        return false;
                    };
                    if bindings.iter().any(|(s, _)| *s == loop_name) {
                        return false;
                    }
                    if !bindings
                        .iter()
                        .all(|(_, e)| check_loop_expr(loop_name, arity, e, false, syms))
                    {
                        return false;
                    }
                    return check_loop_body(loop_name, arity, &items[2..], tail, syms);
                }
                if head == syms.s_set {
                    if items.len() != 3 {
                        return false;
                    }
                    if items[1].as_sym() == Some(loop_name) {
                        return false;
                    }
                    return check_loop_expr(loop_name, arity, items[2], false, syms);
                }
            }
            // Normal call: neither callee nor args may reference loop_name
            items
                .iter()
                .all(|e| check_loop_expr(loop_name, arity, e, false, syms))
        }
        _ => true,
    }
}

fn expr_has_closure_or_set(expr: &Sexp, param: SymbolId, syms: &SpecialSyms) -> bool {
    let Some(items) = expr.to_proper_list() else {
        return false;
    };
    if items.is_empty() {
        return false;
    }
    if let Some(head) = items[0].as_sym() {
        if head == syms.s_quote {
            return false;
        }
        if head == syms.s_lambda || head == syms.s_define || head == syms.s_guard {
            return true;
        }
        if head == syms.s_set && items.len() == 3 && items[1].as_sym() == Some(param) {
            return true;
        }
    }
    items
        .iter()
        .any(|e| expr_has_closure_or_set(e, param, syms))
}

fn check_loop_body(
    loop_name: SymbolId,
    arity: usize,
    body: &[&Sexp],
    tail: bool,
    syms: &SpecialSyms,
) -> bool {
    for (i, expr) in body.iter().enumerate() {
        let is_last = i + 1 == body.len();
        if !check_loop_expr(loop_name, arity, expr, tail && is_last, syms) {
            return false;
        }
    }
    true
}
