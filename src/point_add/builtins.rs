use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::io::Write;
use std::rc::Rc;

use crate::circuit::{BitId, Op, OperationType, QubitId, RegisterId, NO_BIT, NO_QUBIT, NO_REG};

use super::reader::try_parse_number;
use super::value::{BigInt, HashKey, Interner, NativeFnId, Value};
use super::vm::Vm;

pub fn embedded_lsp(path: &str) -> Option<(&'static str, &'static str)> {
    let base = path.rsplit('/').next().unwrap_or(path);
    match base {
        "gates.lsp" => Some(("gates.lsp", include_str!("lsp/gates.lsp"))),
        "emit-ops-bin.lsp" => Some(("emit-ops-bin.lsp", include_str!("lsp/emit-ops-bin.lsp"))),
        "emit-stream.lsp" => Some(("emit-stream.lsp", include_str!("lsp/emit-stream.lsp"))),
        "secp256k1.lsp" => Some(("secp256k1.lsp", include_str!("lsp/secp256k1.lsp"))),
        "pingpong-gcd.lsp" => Some(("pingpong-gcd.lsp", include_str!("lsp/pingpong-gcd.lsp"))),
        "y15-onefold.lsp" => Some(("y15-onefold.lsp", include_str!("lsp/y15-onefold.lsp"))),
        "leapfrog-gcd.lsp" => Some(("leapfrog-gcd.lsp", include_str!("lsp/leapfrog-gcd.lsp"))),
        "karatsuba-square.lsp" => Some((
            "karatsuba-square.lsp",
            include_str!("lsp/karatsuba-square.lsp"),
        )),
        "coord-vented.lsp" => Some(("coord-vented.lsp", include_str!("lsp/coord-vented.lsp"))),
        "champion-nov2026.lsp" => Some((
            "champion-nov2026.lsp",
            include_str!("lsp/champion-nov2026.lsp"),
        )),
        _ => None,
    }
}

pub fn register_builtins(vm: &mut Vm) {
    let table: &[(&str, NativeFnId)] = &[
        ("+", NativeFnId::Add),
        ("-", NativeFnId::Sub),
        ("*", NativeFnId::Mul),
        ("/", NativeFnId::Div),
        ("=", NativeFnId::NumEq),
        ("<", NativeFnId::Lt),
        ("<=", NativeFnId::Le),
        (">", NativeFnId::Gt),
        (">=", NativeFnId::Ge),
        ("quotient", NativeFnId::Quotient),
        ("remainder", NativeFnId::Remainder),
        ("modulo", NativeFnId::Modulo),
        ("expt", NativeFnId::Expt),
        ("min", NativeFnId::Min),
        ("max", NativeFnId::Max),
        ("odd?", NativeFnId::OddP),
        ("abs", NativeFnId::Abs),
        ("inexact", NativeFnId::Inexact),
        ("not", NativeFnId::Not),
        ("eq?", NativeFnId::EqP),
        ("equal?", NativeFnId::EqualP),
        ("null?", NativeFnId::NullP),
        ("pair?", NativeFnId::PairP),
        ("vector?", NativeFnId::VectorP),
        ("integer?", NativeFnId::IntegerP),
        ("number?", NativeFnId::NumberP),
        ("string?", NativeFnId::StringP),
        ("symbol?", NativeFnId::SymbolP),
        ("boolean?", NativeFnId::BooleanP),
        ("procedure?", NativeFnId::ProcedureP),
        ("cons", NativeFnId::Cons),
        ("car", NativeFnId::Car),
        ("cdr", NativeFnId::Cdr),
        ("caar", NativeFnId::Caar),
        ("cadr", NativeFnId::Cadr),
        ("cdar", NativeFnId::Cdar),
        ("cddr", NativeFnId::Cddr),
        ("caddr", NativeFnId::Caddr),
        ("cdddr", NativeFnId::Cdddr),
        ("cadddr", NativeFnId::Cadddr),
        ("set-car!", NativeFnId::SetCar),
        ("list", NativeFnId::List),
        ("length", NativeFnId::Length),
        ("append", NativeFnId::Append),
        ("reverse", NativeFnId::Reverse),
        ("list-ref", NativeFnId::ListRef),
        ("list->vector", NativeFnId::ListToVector),
        ("vector->list", NativeFnId::VectorToList),
        ("assoc", NativeFnId::Assoc),
        ("assq", NativeFnId::Assq),
        ("member", NativeFnId::Member),
        ("memv", NativeFnId::Memv),
        ("map", NativeFnId::Map),
        ("for-each", NativeFnId::ForEach),
        ("vector", NativeFnId::Vector),
        ("make-vector", NativeFnId::MakeVector),
        ("vector-length", NativeFnId::VectorLength),
        ("vector-ref", NativeFnId::VectorRef),
        ("vector-set!", NativeFnId::VectorSet),
        ("make-hash-table", NativeFnId::MakeHashTable),
        ("hash-table-ref", NativeFnId::HashTableRef),
        ("hash-table-set!", NativeFnId::HashTableSet),
        ("hash-table-exists?", NativeFnId::HashTableExists),
        ("hash-table-delete!", NativeFnId::HashTableDelete),
        ("hash-table-keys", NativeFnId::HashTableKeys),
        ("hash-table-size", NativeFnId::HashTableSize),
        ("gensym", NativeFnId::Gensym),
        ("string-append", NativeFnId::StringAppend),
        ("string-length", NativeFnId::StringLength),
        ("string->symbol", NativeFnId::StringToSymbol),
        ("symbol->string", NativeFnId::SymbolToString),
        ("number->string", NativeFnId::NumberToString),
        ("string->number", NativeFnId::StringToNumber),
        ("string=?", NativeFnId::StringEq),
        ("string-ref", NativeFnId::StringRef),
        ("substring", NativeFnId::Substring),
        ("char=?", NativeFnId::CharEq),
        ("make-string", NativeFnId::MakeString),
        ("integer->char", NativeFnId::IntegerToChar),
        ("display", NativeFnId::Display),
        ("write", NativeFnId::Write),
        ("write-string", NativeFnId::WriteString),
        ("newline", NativeFnId::Newline),
        ("error", NativeFnId::Error),
        ("load", NativeFnId::Load),
        ("get-environment-variable", NativeFnId::GetEnv),
        ("point", NativeFnId::Point),
        ("circuit-stream-open!", NativeFnId::CircuitStreamOpen),
        ("circuit-stream-emit!", NativeFnId::CircuitStreamEmit),
        ("circuit-stream-close!", NativeFnId::CircuitStreamClose),
        (
            "circuit-stream-phase-enter!",
            NativeFnId::CircuitStreamPhaseEnter,
        ),
        (
            "circuit-stream-phase-leave!",
            NativeFnId::CircuitStreamPhaseLeave,
        ),
    ];
    for &(name, id) in table {
        vm.define_global(name, Value::NativeFn(id));
    }
}

// ── Numeric helpers ──────────────────────────────────────────────────

#[inline]
fn to_bigint(v: &Value) -> Result<BigInt, String> {
    match v {
        Value::Int(i) => Ok(BigInt::from_i64(*i)),
        Value::BigInt(b) => Ok((**b).clone()),
        _ => Err(format!("expected integer, got {}", v.type_name())),
    }
}

#[inline]
fn to_f64(v: &Value) -> Result<f64, String> {
    match v {
        Value::Int(i) => Ok(*i as f64),
        Value::BigInt(b) => Ok(b.to_f64()),
        Value::Float(f) => Ok(*f),
        _ => Err(format!("expected number, got {}", v.type_name())),
    }
}

#[inline]
pub fn num_add2(a: &Value, b: &Value) -> Result<Value, String> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => match x.checked_add(*y) {
            Some(r) => Ok(Value::Int(r)),
            None => Ok(BigInt::from_i64(*x).add(&BigInt::from_i64(*y))?.into_value()),
        },
        (Value::Float(_), _) | (_, Value::Float(_)) => Ok(Value::Float(to_f64(a)? + to_f64(b)?)),
        _ => Ok(to_bigint(a)?.add(&to_bigint(b)?)?.into_value()),
    }
}

#[inline]
pub fn num_sub2(a: &Value, b: &Value) -> Result<Value, String> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => match x.checked_sub(*y) {
            Some(r) => Ok(Value::Int(r)),
            None => Ok(BigInt::from_i64(*x).sub(&BigInt::from_i64(*y))?.into_value()),
        },
        (Value::Float(_), _) | (_, Value::Float(_)) => Ok(Value::Float(to_f64(a)? - to_f64(b)?)),
        _ => Ok(to_bigint(a)?.sub(&to_bigint(b)?)?.into_value()),
    }
}

#[inline]
pub fn num_mul2(a: &Value, b: &Value) -> Result<Value, String> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => match x.checked_mul(*y) {
            Some(r) => Ok(Value::Int(r)),
            None => Ok(BigInt::from_i64(*x).mul(&BigInt::from_i64(*y))?.into_value()),
        },
        (Value::Float(_), _) | (_, Value::Float(_)) => Ok(Value::Float(to_f64(a)? * to_f64(b)?)),
        _ => Ok(to_bigint(a)?.mul(&to_bigint(b)?)?.into_value()),
    }
}

#[inline]
pub fn num_neg(a: &Value) -> Result<Value, String> {
    match a {
        Value::Int(x) => match x.checked_neg() {
            Some(r) => Ok(Value::Int(r)),
            None => Ok(BigInt::from_i64(*x).negate().into_value()),
        },
        Value::BigInt(b) => Ok(b.negate().into_value()),
        Value::Float(f) => Ok(Value::Float(-*f)),
        _ => Err(format!("expected number, got {}", a.type_name())),
    }
}

#[inline]
pub fn num_cmp(a: &Value, b: &Value) -> Result<Ordering, String> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => Ok(x.cmp(y)),
        (Value::Float(_), _) | (_, Value::Float(_)) => {
            let fx = to_f64(a)?;
            let fy = to_f64(b)?;
            fx.partial_cmp(&fy)
                .ok_or_else(|| "NaN in numeric comparison".to_string())
        }
        _ => Ok(to_bigint(a)?.cmp(&to_bigint(b)?)),
    }
}

pub fn num_quotient(a: &Value, b: &Value) -> Result<Value, String> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => {
            if *y == 0 {
                return Err("division by zero".to_string());
            }
            if *x == i64::MIN && *y == -1 {
                return Ok(BigInt::from_i64(*x).negate().into_value());
            }
            Ok(Value::Int(*x / *y))
        }
        _ => {
            let (q, _) = to_bigint(a)?.div_rem(&to_bigint(b)?)?;
            Ok(q.into_value())
        }
    }
}

pub fn num_remainder(a: &Value, b: &Value) -> Result<Value, String> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => {
            if *y == 0 {
                return Err("division by zero".to_string());
            }
            if *x == i64::MIN && *y == -1 {
                return Ok(Value::Int(0));
            }
            Ok(Value::Int(*x % *y))
        }
        _ => {
            let (_, r) = to_bigint(a)?.div_rem(&to_bigint(b)?)?;
            Ok(r.into_value())
        }
    }
}

pub fn num_modulo(a: &Value, b: &Value) -> Result<Value, String> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => {
            if *y == 0 {
                return Err("division by zero".to_string());
            }
            if *x == i64::MIN && *y == -1 {
                return Ok(Value::Int(0));
            }
            let mut r = *x % *y;
            if (r > 0 && *y < 0) || (r < 0 && *y > 0) {
                r += *y;
            }
            Ok(Value::Int(r))
        }
        _ => Ok(to_bigint(a)?.modulo(&to_bigint(b)?)?.into_value()),
    }
}

fn num_expt(a: &Value, b: &Value) -> Result<Value, String> {
    if matches!(a, Value::Int(_) | Value::BigInt(_))
        && matches!(b, Value::Int(_) | Value::BigInt(_))
    {
        if let Value::Int(exp) = b {
            if *exp >= 0 && *exp <= u32::MAX as i64 {
                return Ok(to_bigint(a)?.pow_u32(*exp as u32)?.into_value());
            }
        }
    }
    Ok(Value::Float(to_f64(a)?.powf(to_f64(b)?)))
}

// ── List helpers ─────────────────────────────────────────────────────

#[inline]
pub fn car(v: &Value) -> Result<Value, String> {
    match v {
        Value::Wire(s, _) => Ok(Value::Sym(*s)),
        Value::Pair(p) => Ok(p.borrow().0.clone()),
        _ => Err(format!("car: expected pair, got {}", v.type_name())),
    }
}

#[inline]
pub fn cdr(v: &Value) -> Result<Value, String> {
    match v {
        Value::Wire(_, i) => Ok(Value::Int(*i as i64)),
        Value::Pair(p) => Ok(p.borrow().1.clone()),
        _ => Err(format!("cdr: expected pair, got {}", v.type_name())),
    }
}

fn list_to_vec(v: &Value) -> Result<Vec<Value>, String> {
    let mut out = Vec::new();
    let mut cur = v.clone();
    while let Value::Pair(p) = cur {
        let (a, d) = {
            let b = p.borrow();
            (b.0.clone(), b.1.clone())
        };
        out.push(a);
        cur = d;
    }
    if !matches!(cur, Value::Nil) {
        return Err("expected proper list".to_string());
    }
    Ok(out)
}

pub fn vec_to_list(items: &[Value]) -> Value {
    let mut acc = Value::Nil;
    for v in items.iter().rev() {
        acc = Value::cons(v.clone(), acc);
    }
    acc
}

fn check_int_index(who: &str, v: &Value, len: usize) -> Result<usize, String> {
    let i = match v {
        Value::Int(i) => *i,
        _ => return Err(format!("{who}: expected integer index, got {}", v.type_name())),
    };
    if i < 0 || (i as usize) >= len {
        return Err(format!("{who}: index {i} out of bounds (len {len})"));
    }
    Ok(i as usize)
}

fn parse_op_kind(v: &Value, interner: &Interner) -> Result<OperationType, String> {
    let k: u32 = match v {
        Value::Int(i) if (0..=17).contains(i) => *i as u32,
        Value::Sym(s) => match interner.resolve(*s) {
            "neg" => 0,
            "register" | "reg" => 1,
            "append-to-register" | "append-reg" | "append" => 2,
            "bit-invert" | "bit-not" => 3,
            "bit-store0" | "bit-store-0" | "b0" => 4,
            "bit-store1" | "bit-store-1" | "b1" => 5,
            "x" => 6,
            "z" => 7,
            "cx" => 8,
            "cz" => 9,
            "swap" => 10,
            "r" | "reset" => 11,
            "hmr" => 12,
            "ccx" => 13,
            "ccz" => 14,
            "push-condition" | "push-cond" => 15,
            "pop-condition" | "pop-cond" => 16,
            "debug-print" | "debug" | "nop" => 17,
            other => return Err(format!("circuit-stream-emit!: unknown op-kind symbol {other}")),
        },
        _ => return Err(format!("circuit-stream-emit!: invalid op-kind {}", v.type_name())),
    };
    Ok(match k {
        0 => OperationType::Neg,
        1 => OperationType::Register,
        2 => OperationType::AppendToRegister,
        3 => OperationType::BitInvert,
        4 => OperationType::BitStore0,
        5 => OperationType::BitStore1,
        6 => OperationType::X,
        7 => OperationType::Z,
        8 => OperationType::CX,
        9 => OperationType::CZ,
        10 => OperationType::Swap,
        11 => OperationType::R,
        12 => OperationType::Hmr,
        13 => OperationType::CCX,
        14 => OperationType::CCZ,
        15 => OperationType::PushCondition,
        16 => OperationType::PopCondition,
        17 => OperationType::DebugPrint,
        _ => unreachable!(),
    })
}

#[inline]
fn parse_slot(v: Option<&Value>) -> Result<u64, String> {
    let Some(v) = v else {
        return Ok(u64::MAX);
    };
    match v {
        Value::Bool(false) => Ok(u64::MAX),
        Value::Int(i) => {
            if *i < 0 {
                Ok(u64::MAX)
            } else {
                Ok(*i as u64)
            }
        }
        Value::BigInt(b) => {
            if b.neg {
                Ok(u64::MAX)
            } else {
                b.to_u64()
                    .ok_or_else(|| "circuit-stream-emit!: slot exceeds u64".to_string())
            }
        }
        _ => Err(format!(
            "circuit-stream-emit!: slot must be int or #f, got {}",
            v.type_name()
        )),
    }
}

pub fn call_native(vm: &mut Vm, id: NativeFnId, args: &[Value]) -> Result<Value, String> {
    match id {
        NativeFnId::Add => {
            if args.is_empty() {
                return Ok(Value::Int(0));
            }
            let mut acc = args[0].clone();
            for a in &args[1..] {
                acc = num_add2(&acc, a)?;
            }
            Ok(acc)
        }
        NativeFnId::Sub => {
            if args.is_empty() {
                return Err("- expects at least 1 arg".to_string());
            }
            if args.len() == 1 {
                return num_neg(&args[0]);
            }
            let mut acc = args[0].clone();
            for a in &args[1..] {
                acc = num_sub2(&acc, a)?;
            }
            Ok(acc)
        }
        NativeFnId::Mul => {
            if args.is_empty() {
                return Ok(Value::Int(1));
            }
            let mut acc = args[0].clone();
            for a in &args[1..] {
                acc = num_mul2(&acc, a)?;
            }
            Ok(acc)
        }
        NativeFnId::Div => {
            if args.is_empty() {
                return Err("/ expects at least 1 arg".to_string());
            }
            if args.len() == 1 {
                return Ok(Value::Float(1.0 / to_f64(&args[0])?));
            }
            let mut acc = to_f64(&args[0])?;
            for a in &args[1..] {
                let d = to_f64(a)?;
                if d == 0.0 {
                    return Err("division by zero".to_string());
                }
                acc /= d;
            }
            Ok(Value::Float(acc))
        }
        NativeFnId::NumEq => cmp_chain(args, |o| o == Ordering::Equal),
        NativeFnId::Lt => cmp_chain(args, |o| o == Ordering::Less),
        NativeFnId::Le => cmp_chain(args, |o| o != Ordering::Greater),
        NativeFnId::Gt => cmp_chain(args, |o| o == Ordering::Greater),
        NativeFnId::Ge => cmp_chain(args, |o| o != Ordering::Less),
        NativeFnId::Quotient => {
            check_arity("quotient", args, 2)?;
            num_quotient(&args[0], &args[1])
        }
        NativeFnId::Remainder => {
            check_arity("remainder", args, 2)?;
            num_remainder(&args[0], &args[1])
        }
        NativeFnId::Modulo => {
            check_arity("modulo", args, 2)?;
            num_modulo(&args[0], &args[1])
        }
        NativeFnId::Expt => {
            check_arity("expt", args, 2)?;
            num_expt(&args[0], &args[1])
        }
        NativeFnId::Min => {
            if args.is_empty() {
                return Err("min expects at least 1 arg".to_string());
            }
            let mut any_float = matches!(args[0], Value::Float(_));
            let mut best = args[0].clone();
            for a in &args[1..] {
                if matches!(a, Value::Float(_)) {
                    any_float = true;
                }
                if num_cmp(a, &best)? == Ordering::Less {
                    best = a.clone();
                }
            }
            if any_float {
                Ok(Value::Float(to_f64(&best)?))
            } else {
                Ok(best)
            }
        }
        NativeFnId::Max => {
            if args.is_empty() {
                return Err("max expects at least 1 arg".to_string());
            }
            let mut any_float = matches!(args[0], Value::Float(_));
            let mut best = args[0].clone();
            for a in &args[1..] {
                if matches!(a, Value::Float(_)) {
                    any_float = true;
                }
                if num_cmp(a, &best)? == Ordering::Greater {
                    best = a.clone();
                }
            }
            if any_float {
                Ok(Value::Float(to_f64(&best)?))
            } else {
                Ok(best)
            }
        }
        NativeFnId::OddP => {
            check_arity("odd?", args, 1)?;
            match &args[0] {
                Value::Int(i) => Ok(Value::Bool((i & 1) != 0)),
                Value::BigInt(b) => Ok(Value::Bool(b.is_odd())),
                other => Err(format!("odd?: expected integer, got {}", other.type_name())),
            }
        }
        NativeFnId::Abs => {
            check_arity("abs", args, 1)?;
            match &args[0] {
                Value::Int(i) => {
                    if *i < 0 {
                        num_neg(&args[0])
                    } else {
                        Ok(Value::Int(*i))
                    }
                }
                Value::BigInt(b) => {
                    if b.neg {
                        Ok(b.negate().into_value())
                    } else {
                        Ok(args[0].clone())
                    }
                }
                Value::Float(f) => Ok(Value::Float(f.abs())),
                other => Err(format!("abs: expected number, got {}", other.type_name())),
            }
        }
        NativeFnId::Inexact => {
            check_arity("inexact", args, 1)?;
            Ok(Value::Float(to_f64(&args[0])?))
        }

        // Predicates
        NativeFnId::Not => {
            check_arity("not", args, 1)?;
            Ok(Value::Bool(!args[0].is_truthy()))
        }
        NativeFnId::EqP => {
            check_arity("eq?", args, 2)?;
            Ok(Value::Bool(args[0].eq_p(&args[1])))
        }
        NativeFnId::EqualP => {
            check_arity("equal?", args, 2)?;
            Ok(Value::Bool(args[0].equal_p(&args[1])))
        }
        NativeFnId::NullP => {
            check_arity("null?", args, 1)?;
            Ok(Value::Bool(matches!(args[0], Value::Nil)))
        }
        NativeFnId::PairP => {
            check_arity("pair?", args, 1)?;
            Ok(Value::Bool(matches!(
                args[0],
                Value::Pair(_) | Value::Wire(_, _)
            )))
        }
        NativeFnId::VectorP => {
            check_arity("vector?", args, 1)?;
            Ok(Value::Bool(matches!(args[0], Value::Vec(_))))
        }
        NativeFnId::IntegerP => {
            check_arity("integer?", args, 1)?;
            Ok(Value::Bool(matches!(
                args[0],
                Value::Int(_) | Value::BigInt(_)
            )))
        }
        NativeFnId::NumberP => {
            check_arity("number?", args, 1)?;
            Ok(Value::Bool(matches!(
                args[0],
                Value::Int(_) | Value::BigInt(_) | Value::Float(_)
            )))
        }
        NativeFnId::StringP => {
            check_arity("string?", args, 1)?;
            Ok(Value::Bool(matches!(args[0], Value::Str(_))))
        }
        NativeFnId::SymbolP => {
            check_arity("symbol?", args, 1)?;
            Ok(Value::Bool(matches!(args[0], Value::Sym(_))))
        }
        NativeFnId::BooleanP => {
            check_arity("boolean?", args, 1)?;
            Ok(Value::Bool(matches!(args[0], Value::Bool(_))))
        }
        NativeFnId::ProcedureP => {
            check_arity("procedure?", args, 1)?;
            Ok(Value::Bool(matches!(
                args[0],
                Value::Closure(_) | Value::NativeFn(_)
            )))
        }

        // Pairs & lists
        NativeFnId::Cons => {
            check_arity("cons", args, 2)?;
            Ok(Value::cons(args[0].clone(), args[1].clone()))
        }
        NativeFnId::Car => {
            check_arity("car", args, 1)?;
            car(&args[0])
        }
        NativeFnId::Cdr => {
            check_arity("cdr", args, 1)?;
            cdr(&args[0])
        }
        NativeFnId::Caar => {
            check_arity("caar", args, 1)?;
            car(&car(&args[0])?)
        }
        NativeFnId::Cadr => {
            check_arity("cadr", args, 1)?;
            car(&cdr(&args[0])?)
        }
        NativeFnId::Cdar => {
            check_arity("cdar", args, 1)?;
            cdr(&car(&args[0])?)
        }
        NativeFnId::Cddr => {
            check_arity("cddr", args, 1)?;
            cdr(&cdr(&args[0])?)
        }
        NativeFnId::Caddr => {
            check_arity("caddr", args, 1)?;
            car(&cdr(&cdr(&args[0])?)?)
        }
        NativeFnId::Cdddr => {
            check_arity("cdddr", args, 1)?;
            cdr(&cdr(&cdr(&args[0])?)?)
        }
        NativeFnId::Cadddr => {
            check_arity("cadddr", args, 1)?;
            car(&cdr(&cdr(&cdr(&args[0])?)?)?)
        }
        NativeFnId::SetCar => {
            check_arity("set-car!", args, 2)?;
            match &args[0] {
                Value::Pair(p) => {
                    p.borrow_mut().0 = args[1].clone();
                    Ok(Value::Void)
                }
                other => Err(format!("set-car!: expected pair, got {}", other.type_name())),
            }
        }
        NativeFnId::List => Ok(vec_to_list(args)),
        NativeFnId::Length => {
            check_arity("length", args, 1)?;
            let mut n = 0i64;
            let mut cur = args[0].clone();
            while let Value::Pair(p) = cur {
                n += 1;
                cur = p.borrow().1.clone();
            }
            if !matches!(cur, Value::Nil) {
                return Err("length: improper list".to_string());
            }
            Ok(Value::Int(n))
        }
        NativeFnId::Append => {
            if args.is_empty() {
                return Ok(Value::Nil);
            }
            if args.len() == 1 {
                return Ok(args[0].clone());
            }
            let mut elems = Vec::new();
            for a in &args[..args.len() - 1] {
                elems.extend(list_to_vec(a)?);
            }
            let mut acc = args[args.len() - 1].clone();
            for v in elems.into_iter().rev() {
                acc = Value::cons(v, acc);
            }
            Ok(acc)
        }
        NativeFnId::Reverse => {
            check_arity("reverse", args, 1)?;
            let mut acc = Value::Nil;
            let mut cur = args[0].clone();
            while let Value::Pair(p) = cur {
                let (a, d) = {
                    let b = p.borrow();
                    (b.0.clone(), b.1.clone())
                };
                acc = Value::cons(a, acc);
                cur = d;
            }
            if !matches!(cur, Value::Nil) {
                return Err("reverse: improper list".to_string());
            }
            Ok(acc)
        }
        NativeFnId::ListRef => {
            check_arity("list-ref", args, 2)?;
            let k = match &args[1] {
                Value::Int(i) if *i >= 0 => *i as usize,
                _ => return Err("list-ref: expected non-negative integer".to_string()),
            };
            let mut cur = args[0].clone();
            for _ in 0..k {
                cur = cdr(&cur)?;
            }
            car(&cur)
        }
        NativeFnId::ListToVector => {
            check_arity("list->vector", args, 1)?;
            let v = list_to_vec(&args[0])?;
            Ok(Value::Vec(Rc::new(RefCell::new(v))))
        }
        NativeFnId::VectorToList => {
            check_arity("vector->list", args, 1)?;
            match &args[0] {
                Value::Vec(v) => Ok(vec_to_list(&v.borrow())),
                other => Err(format!(
                    "vector->list: expected vector, got {}",
                    other.type_name()
                )),
            }
        }
        NativeFnId::Assoc => {
            check_arity("assoc", args, 2)?;
            let key = &args[0];
            let mut cur = args[1].clone();
            while let Value::Pair(p) = cur {
                let (entry, next) = {
                    let b = p.borrow();
                    (b.0.clone(), b.1.clone())
                };
                match &entry {
                    Value::Wire(s, _) => {
                        if Value::Sym(*s).equal_p(key) {
                            return Ok(entry);
                        }
                    }
                    Value::Pair(ep) => {
                        if ep.borrow().0.equal_p(key) {
                            return Ok(entry);
                        }
                    }
                    _ => {}
                }
                cur = next;
            }
            Ok(Value::Bool(false))
        }
        NativeFnId::Assq => {
            check_arity("assq", args, 2)?;
            let key = &args[0];
            let mut cur = args[1].clone();
            while let Value::Pair(p) = cur {
                let (entry, next) = {
                    let b = p.borrow();
                    (b.0.clone(), b.1.clone())
                };
                match &entry {
                    Value::Wire(s, _) => {
                        if Value::Sym(*s).eq_p(key) {
                            return Ok(entry);
                        }
                    }
                    Value::Pair(ep) => {
                        if ep.borrow().0.eq_p(key) {
                            return Ok(entry);
                        }
                    }
                    _ => {}
                }
                cur = next;
            }
            Ok(Value::Bool(false))
        }
        NativeFnId::Member => {
            check_arity("member", args, 2)?;
            let key = &args[0];
            let mut cur = args[1].clone();
            while let Value::Pair(p) = cur.clone() {
                let (head, next) = {
                    let b = p.borrow();
                    (b.0.clone(), b.1.clone())
                };
                if head.equal_p(key) {
                    return Ok(cur);
                }
                cur = next;
            }
            Ok(Value::Bool(false))
        }
        NativeFnId::Memv => {
            check_arity("memv", args, 2)?;
            let key = &args[0];
            let mut cur = args[1].clone();
            while let Value::Pair(p) = cur.clone() {
                let (head, next) = {
                    let b = p.borrow();
                    (b.0.clone(), b.1.clone())
                };
                if head.eqv_p(key) {
                    return Ok(cur);
                }
                cur = next;
            }
            Ok(Value::Bool(false))
        }
        NativeFnId::Map => {
            if args.len() < 2 {
                return Err("map expects procedure and at least 1 list".to_string());
            }
            let proc = args[0].clone();
            let lists: Vec<Vec<Value>> = args[1..]
                .iter()
                .map(list_to_vec)
                .collect::<Result<_, _>>()?;
            let min_len = lists.iter().map(|l| l.len()).min().unwrap_or(0);
            let mut results = Vec::with_capacity(min_len);
            let mut call_args = Vec::with_capacity(lists.len());
            for i in 0..min_len {
                call_args.clear();
                for l in &lists {
                    call_args.push(l[i].clone());
                }
                results.push(vm.call_value(&proc, &call_args)?);
            }
            Ok(vec_to_list(&results))
        }
        NativeFnId::ForEach => {
            if args.len() < 2 {
                return Err("for-each expects procedure and at least 1 list".to_string());
            }
            let proc = args[0].clone();
            if args.len() == 2 {
                let mut cur = args[1].clone();
                let mut one = [Value::Void];
                while let Value::Pair(p) = cur {
                    let (head, next) = {
                        let b = p.borrow();
                        (b.0.clone(), b.1.clone())
                    };
                    one[0] = head;
                    vm.call_value(&proc, &one)?;
                    cur = next;
                }
                return Ok(Value::Void);
            }
            let lists: Vec<Vec<Value>> = args[1..]
                .iter()
                .map(list_to_vec)
                .collect::<Result<_, _>>()?;
            let min_len = lists.iter().map(|l| l.len()).min().unwrap_or(0);
            let mut call_args = Vec::with_capacity(lists.len());
            for i in 0..min_len {
                call_args.clear();
                for l in &lists {
                    call_args.push(l[i].clone());
                }
                vm.call_value(&proc, &call_args)?;
            }
            Ok(Value::Void)
        }

        // Vectors
        NativeFnId::Vector => Ok(Value::Vec(Rc::new(RefCell::new(args.to_vec())))),
        NativeFnId::MakeVector => {
            if args.is_empty() || args.len() > 2 {
                return Err("make-vector expects 1 or 2 args".to_string());
            }
            let n = match &args[0] {
                Value::Int(i) if *i >= 0 => *i as usize,
                _ => return Err("make-vector: expected non-negative integer".to_string()),
            };
            let fill = if args.len() == 2 {
                args[1].clone()
            } else {
                Value::Bool(false)
            };
            Ok(Value::Vec(Rc::new(RefCell::new(vec![fill; n]))))
        }
        NativeFnId::VectorLength => {
            check_arity("vector-length", args, 1)?;
            match &args[0] {
                Value::Vec(v) => Ok(Value::Int(v.borrow().len() as i64)),
                other => Err(format!(
                    "vector-length: expected vector, got {}",
                    other.type_name()
                )),
            }
        }
        NativeFnId::VectorRef => {
            check_arity("vector-ref", args, 2)?;
            match &args[0] {
                Value::Vec(v) => {
                    let vb = v.borrow();
                    let idx = check_int_index("vector-ref", &args[1], vb.len())?;
                    Ok(vb[idx].clone())
                }
                other => Err(format!(
                    "vector-ref: expected vector, got {}",
                    other.type_name()
                )),
            }
        }
        NativeFnId::VectorSet => {
            check_arity("vector-set!", args, 3)?;
            match &args[0] {
                Value::Vec(v) => {
                    let mut vb = v.borrow_mut();
                    let idx = check_int_index("vector-set!", &args[1], vb.len())?;
                    vb[idx] = args[2].clone();
                    Ok(Value::Void)
                }
                other => Err(format!(
                    "vector-set!: expected vector, got {}",
                    other.type_name()
                )),
            }
        }

        // Hash tables
        NativeFnId::MakeHashTable => Ok(Value::HashTable(Rc::new(RefCell::new(HashMap::new())))),
        NativeFnId::HashTableRef => {
            if args.len() < 2 || args.len() > 3 {
                return Err("hash-table-ref expects 2 or 3 args".to_string());
            }
            let key = HashKey::from_value(&args[1])?;
            let found = match &args[0] {
                Value::HashTable(ht) => ht.borrow().get(&key).cloned(),
                other => {
                    return Err(format!(
                        "hash-table-ref: expected hash-table, got {}",
                        other.type_name()
                    ))
                }
            };
            match found {
                Some(v) => Ok(v),
                None => {
                    if args.len() == 3 {
                        if matches!(args[2], Value::Closure(_) | Value::NativeFn(_)) {
                            vm.call_value(&args[2], &[])
                        } else {
                            Ok(args[2].clone())
                        }
                    } else {
                        Err("hash-table-ref: missing key".to_string())
                    }
                }
            }
        }
        NativeFnId::HashTableSet => {
            check_arity("hash-table-set!", args, 3)?;
            let key = HashKey::from_value(&args[1])?;
            match &args[0] {
                Value::HashTable(ht) => {
                    ht.borrow_mut().insert(key, args[2].clone());
                    Ok(Value::Void)
                }
                other => Err(format!(
                    "hash-table-set!: expected hash-table, got {}",
                    other.type_name()
                )),
            }
        }
        NativeFnId::HashTableExists => {
            check_arity("hash-table-exists?", args, 2)?;
            let key = HashKey::from_value(&args[1])?;
            match &args[0] {
                Value::HashTable(ht) => Ok(Value::Bool(ht.borrow().contains_key(&key))),
                other => Err(format!(
                    "hash-table-exists?: expected hash-table, got {}",
                    other.type_name()
                )),
            }
        }
        NativeFnId::HashTableDelete => {
            check_arity("hash-table-delete!", args, 2)?;
            let key = HashKey::from_value(&args[1])?;
            match &args[0] {
                Value::HashTable(ht) => {
                    ht.borrow_mut().remove(&key);
                    Ok(Value::Void)
                }
                other => Err(format!(
                    "hash-table-delete!: expected hash-table, got {}",
                    other.type_name()
                )),
            }
        }
        NativeFnId::HashTableKeys => {
            check_arity("hash-table-keys", args, 1)?;
            match &args[0] {
                Value::HashTable(ht) => {
                    let mut acc = Value::Nil;
                    for k in ht.borrow().keys() {
                        acc = Value::cons(k.to_value(), acc);
                    }
                    Ok(acc)
                }
                other => Err(format!(
                    "hash-table-keys: expected hash-table, got {}",
                    other.type_name()
                )),
            }
        }
        NativeFnId::HashTableSize => {
            check_arity("hash-table-size", args, 1)?;
            match &args[0] {
                Value::HashTable(ht) => Ok(Value::Int(ht.borrow().len() as i64)),
                other => Err(format!(
                    "hash-table-size: expected hash-table, got {}",
                    other.type_name()
                )),
            }
        }

        // Strings, symbols, I/O, misc
        NativeFnId::Gensym => {
            let n = vm.gensym_counter;
            vm.gensym_counter += 1;
            let name = if let Some(first) = args.first() {
                match first {
                    Value::Sym(s) => format!("{}__{n}", vm.interner.resolve(*s)),
                    Value::Str(s) => format!("{s}__{n}"),
                    _ => format!("__g{n}"),
                }
            } else {
                format!("__g{n}")
            };
            Ok(Value::Sym(vm.interner.intern(&name)))
        }
        NativeFnId::StringAppend => {
            let mut out = String::new();
            for a in args {
                match a {
                    Value::Str(s) => out.push_str(s),
                    other => {
                        return Err(format!(
                            "string-append: expected string, got {}",
                            other.type_name()
                        ))
                    }
                }
            }
            Ok(Value::Str(Rc::new(out)))
        }
        NativeFnId::StringLength => {
            check_arity("string-length", args, 1)?;
            match &args[0] {
                Value::Str(s) => Ok(Value::Int(s.len() as i64)),
                other => Err(format!(
                    "string-length: expected string, got {}",
                    other.type_name()
                )),
            }
        }
        NativeFnId::StringToSymbol => {
            check_arity("string->symbol", args, 1)?;
            match &args[0] {
                Value::Str(s) => Ok(Value::Sym(vm.interner.intern(s))),
                other => Err(format!(
                    "string->symbol: expected string, got {}",
                    other.type_name()
                )),
            }
        }
        NativeFnId::SymbolToString => {
            check_arity("symbol->string", args, 1)?;
            match &args[0] {
                Value::Sym(s) => Ok(Value::Str(Rc::new(vm.interner.resolve(*s).to_string()))),
                other => Err(format!(
                    "symbol->string: expected symbol, got {}",
                    other.type_name()
                )),
            }
        }
        NativeFnId::NumberToString => {
            if args.is_empty() || args.len() > 2 {
                return Err("number->string expects 1 or 2 args".to_string());
            }
            let s = match &args[0] {
                Value::Int(i) => i.to_string(),
                Value::BigInt(b) => b.to_string(),
                Value::Float(f) => format!("{f}"),
                other => {
                    return Err(format!(
                        "number->string: expected number, got {}",
                        other.type_name()
                    ))
                }
            };
            Ok(Value::Str(Rc::new(s)))
        }
        NativeFnId::StringToNumber => {
            if args.is_empty() || args.len() > 2 {
                return Err("string->number expects 1 or 2 args".to_string());
            }
            let s = match &args[0] {
                Value::Str(s) => s.trim(),
                other => {
                    return Err(format!(
                        "string->number: expected string, got {}",
                        other.type_name()
                    ))
                }
            };
            if let Some(sexp) = try_parse_number(s) {
                Ok(sexp.to_value())
            } else {
                Ok(Value::Bool(false))
            }
        }
        NativeFnId::StringEq => {
            check_arity("string=?", args, 2)?;
            match (&args[0], &args[1]) {
                (Value::Str(a), Value::Str(b)) => Ok(Value::Bool(**a == **b)),
                _ => Err("string=?: expected strings".to_string()),
            }
        }
        NativeFnId::StringRef => {
            check_arity("string-ref", args, 2)?;
            match (&args[0], &args[1]) {
                (Value::Str(s), Value::Int(i)) if *i >= 0 => {
                    let idx = *i as usize;
                    if let Some(b) = s.as_bytes().get(idx) {
                        if *b < 0x80 && s.is_ascii() {
                            return Ok(Value::Char(*b as char));
                        }
                    }
                    s.chars()
                        .nth(idx)
                        .map(Value::Char)
                        .ok_or_else(|| format!("string-ref: index {i} out of bounds"))
                }
                _ => Err("string-ref: expected string and non-negative int".to_string()),
            }
        }
        NativeFnId::Substring => {
            if args.len() < 2 || args.len() > 3 {
                return Err("substring expects 2 or 3 args".to_string());
            }
            let s = match &args[0] {
                Value::Str(s) => s,
                other => {
                    return Err(format!(
                        "substring: expected string, got {}",
                        other.type_name()
                    ))
                }
            };
            let start = match &args[1] {
                Value::Int(i) if *i >= 0 => *i as usize,
                _ => return Err("substring: expected non-negative start index".to_string()),
            };
            let end = match args.get(2) {
                Some(Value::Int(i)) if *i >= 0 => *i as usize,
                None => s.len(),
                _ => return Err("substring: expected non-negative end index".to_string()),
            };
            if start > end {
                return Err(format!("substring: start {start} > end {end}"));
            }
            if s.is_ascii() {
                if end > s.len() {
                    return Err(format!("substring: end {end} out of bounds ({})", s.len()));
                }
                return Ok(Value::Str(Rc::new(s[start..end].to_string())));
            }
            let out: String = s.chars().skip(start).take(end - start).collect();
            Ok(Value::Str(Rc::new(out)))
        }
        NativeFnId::CharEq => {
            if args.len() < 2 {
                return Err("char=? expects at least 2 args".to_string());
            }
            let first = match &args[0] {
                Value::Char(c) => *c,
                other => return Err(format!("char=?: expected char, got {}", other.type_name())),
            };
            for a in &args[1..] {
                match a {
                    Value::Char(c) => {
                        if *c != first {
                            return Ok(Value::Bool(false));
                        }
                    }
                    other => {
                        return Err(format!("char=?: expected char, got {}", other.type_name()))
                    }
                }
            }
            Ok(Value::Bool(true))
        }
        NativeFnId::MakeString => {
            if args.is_empty() || args.len() > 2 {
                return Err("make-string expects 1 or 2 args".to_string());
            }
            let n = match &args[0] {
                Value::Int(i) if *i >= 0 => *i as usize,
                _ => return Err("make-string: expected non-negative int".to_string()),
            };
            let ch = match args.get(1) {
                Some(Value::Char(c)) => *c,
                None => '\0',
                Some(other) => {
                    return Err(format!(
                        "make-string: expected char, got {}",
                        other.type_name()
                    ))
                }
            };
            let s: String = std::iter::repeat(ch).take(n).collect();
            Ok(Value::Str(Rc::new(s)))
        }
        NativeFnId::IntegerToChar => {
            check_arity("integer->char", args, 1)?;
            match &args[0] {
                Value::Int(i) if *i >= 0 && *i <= 0x10FFFF => {
                    Ok(Value::Char(char::from_u32(*i as u32).unwrap_or('\0')))
                }
                _ => Err("integer->char: invalid code point".to_string()),
            }
        }
        NativeFnId::Display => {
            if args.is_empty() {
                return Err("display expects 1 or 2 args".to_string());
            }
            let s = args[0].display_str(&vm.interner, false);
            let _ = write!(std::io::stderr(), "{s}");
            Ok(Value::Void)
        }
        NativeFnId::Write => {
            if args.is_empty() {
                return Err("write expects 1 or 2 args".to_string());
            }
            let s = args[0].display_str(&vm.interner, true);
            let _ = write!(std::io::stderr(), "{s}");
            Ok(Value::Void)
        }
        NativeFnId::WriteString => {
            if args.is_empty() {
                return Err("write-string expects 1 or 2 args".to_string());
            }
            if let Value::Str(s) = &args[0] {
                let _ = write!(std::io::stderr(), "{s}");
            }
            Ok(Value::Void)
        }
        NativeFnId::Newline => {
            let _ = writeln!(std::io::stderr());
            Ok(Value::Void)
        }
        NativeFnId::Error => {
            let parts: Vec<String> = args
                .iter()
                .map(|a| a.display_str(&vm.interner, false))
                .collect();
            Err(parts.join(" "))
        }
        NativeFnId::Load => {
            check_arity("load", args, 1)?;
            let path = match &args[0] {
                Value::Str(s) => s.as_str().to_string(),
                other => return Err(format!("load: expected string, got {}", other.type_name())),
            };
            vm.load_embedded(&path)
        }
        NativeFnId::GetEnv => {
            check_arity("get-environment-variable", args, 1)?;
            let name = match &args[0] {
                Value::Str(s) => s.as_str(),
                other => {
                    return Err(format!(
                        "get-environment-variable: expected string, got {}",
                        other.type_name()
                    ))
                }
            };
            match std::env::var(name) {
                Ok(v) => Ok(Value::Str(Rc::new(v))),
                Err(_) => Ok(Value::Bool(false)),
            }
        }
        NativeFnId::Point => {
            check_arity("point", args, 2)?;
            let sym_aff = Value::Sym(vm.interner.intern("affine"));
            Ok(vec_to_list(&[sym_aff, args[0].clone(), args[1].clone()]))
        }

        // Native C-sink FFI -> directly pushes `crate::circuit::Op` into `vm.ops`!
        NativeFnId::CircuitStreamOpen => {
            vm.ops.clear();
            Ok(Value::Int(0))
        }
        NativeFnId::CircuitStreamEmit => {
            if args.len() < 2 || args.len() > 8 {
                return Err(format!(
                    "circuit-stream-emit!: expected 2..8 args, got {}",
                    args.len()
                ));
            }
            let kind = parse_op_kind(&args[1], &vm.interner)?;
            let q2 = parse_slot(args.get(2))?;
            let q1 = parse_slot(args.get(3))?;
            let qt = parse_slot(args.get(4))?;
            let ct = parse_slot(args.get(5))?;
            let cc = parse_slot(args.get(6))?;
            let rt = parse_slot(args.get(7))?;
            vm.ops.push(Op {
                kind,
                q_control2: if q2 == u64::MAX { NO_QUBIT } else { QubitId(q2) },
                q_control1: if q1 == u64::MAX { NO_QUBIT } else { QubitId(q1) },
                q_target: if qt == u64::MAX { NO_QUBIT } else { QubitId(qt) },
                c_target: if ct == u64::MAX { NO_BIT } else { BitId(ct) },
                c_condition: if cc == u64::MAX { NO_BIT } else { BitId(cc) },
                r_target: if rt == u64::MAX {
                    NO_REG
                } else {
                    RegisterId(rt)
                },
            });
            Ok(Value::Void)
        }
        NativeFnId::CircuitStreamClose => Ok(Value::Nil),
        NativeFnId::CircuitStreamPhaseEnter | NativeFnId::CircuitStreamPhaseLeave => {
            Ok(Value::Void)
        }

        // Fast native stream sink & gate/wire/lf-lin accelerators
        NativeFnId::FastMakeStreamSink
        | NativeFnId::FastSinkEmit
        | NativeFnId::FastSinkFlush
        | NativeFnId::FastSinkCount
        | NativeFnId::FastSinkEmitReg
        | NativeFnId::FastSinkCloseTrace
        | NativeFnId::FastSinkEmitRegBits
        | NativeFnId::FastSinkReport
        | NativeFnId::FastSinkPhaseEnter
        | NativeFnId::FastSinkPhaseLeave
        | NativeFnId::FastGateX
        | NativeFnId::FastGateZ
        | NativeFnId::FastGateCx
        | NativeFnId::FastGateCz
        | NativeFnId::FastGateCcx
        | NativeFnId::FastGateCcz
        | NativeFnId::FastGateR
        | NativeFnId::FastGateHmr
        | NativeFnId::FastGateXIf
        | NativeFnId::FastGateZIf
        | NativeFnId::FastGateCxIf
        | NativeFnId::FastGateCzIf
        | NativeFnId::FastGateCcxIf
        | NativeFnId::FastGateCczIf
        | NativeFnId::FastGateBitInvert
        | NativeFnId::FastGateBitStore0
        | NativeFnId::FastGateBitStore1
        | NativeFnId::FastGatePushCond
        | NativeFnId::FastGatePopCond
        | NativeFnId::FastAlloc
        | NativeFnId::FastFree
        | NativeFnId::FastReacquire
        | NativeFnId::FastWX
        | NativeFnId::FastWZ
        | NativeFnId::FastWCx
        | NativeFnId::FastWCz
        | NativeFnId::FastWCcx
        | NativeFnId::FastWCcz
        | NativeFnId::FastWHmr
        | NativeFnId::FastWXIf
        | NativeFnId::FastWZIf
        | NativeFnId::FastWCxIf
        | NativeFnId::FastWCzIf
        | NativeFnId::FastWEqP
        | NativeFnId::FastWSwap
        | NativeFnId::FastWCSwap
        | NativeFnId::FastWSlice
        | NativeFnId::FastWAppend
        | NativeFnId::FastWAppendWire
        | NativeFnId::FastLfWMem
        | NativeFnId::FastLfWRem
        | NativeFnId::FastLfLinXor
        | NativeFnId::FastLfLinXorInto
        | NativeFnId::FastPpStreaming
        | NativeFnId::FastPpAllocBit
        | NativeFnId::FastPpFreeBit
        | NativeFnId::FastWAllocWire
        | NativeFnId::FastWFreeWire
        | NativeFnId::FastWCxAll
        | NativeFnId::FastWXAll
        | NativeFnId::FastWCxPairs
        | NativeFnId::FastWAndEraseKeep
        | NativeFnId::FastLfLinFoldPivot
        | NativeFnId::FastLfLinAnd
        | NativeFnId::FastLfLinAndErase
        | NativeFnId::FastLfLinMaj
        | NativeFnId::FastLfLinMajErase
        | NativeFnId::FastLfLinCzIf => vm.call_fast_sink(id, args),
    }
}

fn check_arity(name: &str, args: &[Value], expected: usize) -> Result<(), String> {
    if args.len() != expected {
        Err(format!(
            "{name}: expected {expected} args, got {}",
            args.len()
        ))
    } else {
        Ok(())
    }
}

fn cmp_chain(args: &[Value], pred: impl Fn(Ordering) -> bool) -> Result<Value, String> {
    if args.len() < 2 {
        return Err("numeric comparison expects at least 2 args".to_string());
    }
    for w in args.windows(2) {
        if !pred(num_cmp(&w[0], &w[1])?) {
            return Ok(Value::Bool(false));
        }
    }
    Ok(Value::Bool(true))
}
