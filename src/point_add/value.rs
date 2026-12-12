use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;

use ruint::Uint;

pub type U1024 = Uint<1024, 16>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SymbolId(pub u32);

pub struct Interner {
    names: Vec<String>,
    map: HashMap<String, SymbolId>,
    anon_free: Vec<SymbolId>,
}

impl Interner {
    pub fn new() -> Self {
        Self {
            names: Vec::with_capacity(2048),
            map: HashMap::with_capacity(2048),
            anon_free: Vec::with_capacity(1024),
        }
    }

    pub fn intern(&mut self, s: &str) -> SymbolId {
        if let Some(&id) = self.map.get(s) {
            return id;
        }
        let id = SymbolId(self.names.len() as u32);
        self.names.push(s.to_owned());
        self.map.insert(s.to_owned(), id);
        id
    }

    #[inline]
    pub fn intern_fresh_anon(&mut self) -> SymbolId {
        if let Some(id) = self.anon_free.pop() {
            return id;
        }
        let id = SymbolId(self.names.len() as u32);
        self.names.push(String::new());
        id
    }

    #[inline]
    pub fn free_anon(&mut self, id: SymbolId) {
        if let Some(s) = self.names.get(id.0 as usize) {
            if s.is_empty() {
                self.anon_free.push(id);
            }
        }
    }

    #[inline]
    pub fn resolve(&self, id: SymbolId) -> &str {
        let s = &self.names[id.0 as usize];
        if s.is_empty() { "__anon" } else { s }
    }
}

/// Signed 1024-bit exact integer backed by `ruint::Uint<1024, 16>`.
/// Invariant: if `mag == 0`, then `neg == false`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BigInt {
    pub neg: bool,
    pub mag: U1024,
}

impl BigInt {
    #[inline]
    pub fn zero() -> Self {
        Self {
            neg: false,
            mag: U1024::ZERO,
        }
    }

    #[inline]
    pub fn from_i64(n: i64) -> Self {
        if n < 0 {
            Self {
                neg: true,
                mag: U1024::from(n.unsigned_abs()),
            }
        } else {
            Self {
                neg: false,
                mag: U1024::from(n as u64),
            }
        }
    }

    #[inline]
    pub fn from_u64(n: u64) -> Self {
        Self {
            neg: false,
            mag: U1024::from(n),
        }
    }

    #[inline]
    pub fn from_parts(neg: bool, mag: U1024) -> Self {
        if mag.is_zero() {
            Self::zero()
        } else {
            Self { neg, mag }
        }
    }

    pub fn from_str_radix(s: &str, radix: u64) -> Result<Self, String> {
        let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
            (true, r)
        } else if let Some(r) = s.strip_prefix('+') {
            (false, r)
        } else {
            (false, s)
        };
        if rest.is_empty() {
            return Err(format!("invalid integer literal: {s}"));
        }
        let mag = U1024::from_str_radix(rest, radix)
            .map_err(|e| format!("invalid base-{radix} integer '{s}': {e}"))?;
        Ok(Self::from_parts(neg, mag))
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.mag.is_zero()
    }

    #[inline]
    pub fn is_odd(&self) -> bool {
        self.mag.bit(0)
    }

    #[inline]
    pub fn negate(&self) -> Self {
        if self.mag.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: !self.neg,
                mag: self.mag,
            }
        }
    }

    pub fn to_i64(&self) -> Option<i64> {
        let limbs = self.mag.as_limbs();
        for &l in &limbs[1..] {
            if l != 0 {
                return None;
            }
        }
        let lo = limbs[0];
        if !self.neg {
            if lo <= i64::MAX as u64 {
                Some(lo as i64)
            } else {
                None
            }
        } else if lo <= (1u64 << 63) {
            Some(0u64.wrapping_sub(lo) as i64)
        } else {
            None
        }
    }

    pub fn to_u64(&self) -> Option<u64> {
        if self.neg {
            return None;
        }
        let limbs = self.mag.as_limbs();
        for &l in &limbs[1..] {
            if l != 0 {
                return None;
            }
        }
        Some(limbs[0])
    }

    pub fn to_f64(&self) -> f64 {
        let mut acc = 0.0f64;
        let limbs = self.mag.as_limbs();
        for &limb in limbs.iter().rev() {
            acc = acc * 18446744073709551616.0 + (limb as f64);
        }
        if self.neg { -acc } else { acc }
    }

    pub fn into_value(self) -> Value {
        if let Some(i) = self.to_i64() {
            Value::Int(i)
        } else {
            Value::BigInt(Rc::new(self))
        }
    }

    pub fn add(&self, other: &Self) -> Result<Self, String> {
        if self.neg == other.neg {
            let mag = self
                .mag
                .checked_add(other.mag)
                .ok_or_else(|| "BigInt addition overflow (>1024 bits)".to_string())?;
            Ok(Self::from_parts(self.neg, mag))
        } else {
            match self.mag.cmp(&other.mag) {
                Ordering::Equal => Ok(Self::zero()),
                Ordering::Greater => Ok(Self::from_parts(self.neg, self.mag - other.mag)),
                Ordering::Less => Ok(Self::from_parts(other.neg, other.mag - self.mag)),
            }
        }
    }

    pub fn sub(&self, other: &Self) -> Result<Self, String> {
        self.add(&other.negate())
    }

    pub fn mul(&self, other: &Self) -> Result<Self, String> {
        if self.is_zero() || other.is_zero() {
            return Ok(Self::zero());
        }
        let mag = self
            .mag
            .checked_mul(other.mag)
            .ok_or_else(|| "BigInt multiplication overflow (>1024 bits)".to_string())?;
        Ok(Self::from_parts(self.neg ^ other.neg, mag))
    }

    /// Truncating division toward zero: returns (quotient, remainder).
    pub fn div_rem(&self, other: &Self) -> Result<(Self, Self), String> {
        if other.is_zero() {
            return Err("division by zero".to_string());
        }
        let (q_mag, r_mag) = self.mag.div_rem(other.mag);
        let q = Self::from_parts(self.neg ^ other.neg, q_mag);
        let r = Self::from_parts(self.neg, r_mag);
        Ok((q, r))
    }

    /// Scheme `modulo`: remainder whose sign matches the divisor `other`.
    pub fn modulo(&self, other: &Self) -> Result<Self, String> {
        let (_, r) = self.div_rem(other)?;
        if !r.is_zero() && r.neg != other.neg {
            r.add(other)
        } else {
            Ok(r)
        }
    }

    pub fn pow_u32(&self, mut exp: u32) -> Result<Self, String> {
        if exp == 0 {
            return Ok(Self::from_i64(1));
        }
        let mut base = self.clone();
        let mut acc = Self::from_i64(1);
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base)?;
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base)?;
            }
        }
        Ok(acc)
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.mag.cmp(&other.mag),
            (true, true) => other.mag.cmp(&self.mag),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.neg {
            write!(f, "-{}", self.mag)
        } else {
            write!(f, "{}", self.mag)
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum HashKey {
    Nil,
    Bool(bool),
    Int(i64),
    BigInt(BigInt),
    Sym(SymbolId),
    Str(String),
    Char(char),
    Wire(SymbolId, u32),
    Pair(Box<HashKey>, Box<HashKey>),
}

impl HashKey {
    pub fn from_value(v: &Value) -> Result<Self, String> {
        match v {
            Value::Nil => Ok(HashKey::Nil),
            Value::Bool(b) => Ok(HashKey::Bool(*b)),
            Value::Int(i) => Ok(HashKey::Int(*i)),
            Value::BigInt(b) => Ok(HashKey::BigInt((**b).clone())),
            Value::Sym(s) => Ok(HashKey::Sym(*s)),
            Value::Str(s) => Ok(HashKey::Str((**s).clone())),
            Value::Char(c) => Ok(HashKey::Char(*c)),
            Value::Wire(s, i) => Ok(HashKey::Wire(*s, *i)),
            Value::Pair(p) => {
                let b = p.borrow();
                if let (Value::Sym(s), Value::Int(i)) = (&b.0, &b.1) {
                    if *i >= 0 && *i <= u32::MAX as i64 {
                        return Ok(HashKey::Wire(*s, *i as u32));
                    }
                }
                Ok(HashKey::Pair(
                    Box::new(HashKey::from_value(&b.0)?),
                    Box::new(HashKey::from_value(&b.1)?),
                ))
            }
            _ => Err(format!("unsupported hash-table key type: {:?}", v.type_name())),
        }
    }

    pub fn to_value(&self) -> Value {
        match self {
            HashKey::Nil => Value::Nil,
            HashKey::Bool(b) => Value::Bool(*b),
            HashKey::Int(i) => Value::Int(*i),
            HashKey::BigInt(b) => Value::BigInt(Rc::new(b.clone())),
            HashKey::Sym(s) => Value::Sym(*s),
            HashKey::Str(s) => Value::Str(Rc::new(s.clone())),
            HashKey::Char(c) => Value::Char(*c),
            HashKey::Wire(s, i) => Value::Wire(*s, *i),
            HashKey::Pair(a, b) => Value::cons(a.to_value(), b.to_value()),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NativeFnId {
    // Arithmetic
    Add,
    Sub,
    Mul,
    Div,
    NumEq,
    Lt,
    Le,
    Gt,
    Ge,
    Quotient,
    Remainder,
    Modulo,
    Expt,
    Min,
    Max,
    OddP,
    Abs,
    Inexact,
    // Predicates
    Not,
    EqP,
    EqualP,
    NullP,
    PairP,
    VectorP,
    IntegerP,
    NumberP,
    StringP,
    SymbolP,
    BooleanP,
    ProcedureP,
    // Pairs & lists
    Cons,
    Car,
    Cdr,
    Caar,
    Cadr,
    Cdar,
    Cddr,
    Caddr,
    Cdddr,
    Cadddr,
    SetCar,
    List,
    Length,
    Append,
    Reverse,
    ListRef,
    ListToVector,
    VectorToList,
    Assoc,
    Assq,
    Member,
    Memv,
    Map,
    ForEach,
    // Vectors
    Vector,
    MakeVector,
    VectorLength,
    VectorRef,
    VectorSet,
    // Hash tables
    MakeHashTable,
    HashTableRef,
    HashTableSet,
    HashTableExists,
    HashTableDelete,
    HashTableKeys,
    HashTableSize,
    // Strings / Symbols / Chars / I/O / Misc
    Gensym,
    StringAppend,
    StringLength,
    StringToSymbol,
    SymbolToString,
    NumberToString,
    StringToNumber,
    StringEq,
    StringRef,
    Substring,
    CharEq,
    MakeString,
    IntegerToChar,
    Display,
    Write,
    WriteString,
    Newline,
    Error,
    Load,
    GetEnv,
    Point,
    // Native C-sink FFI
    CircuitStreamOpen,
    CircuitStreamEmit,
    CircuitStreamClose,
    CircuitStreamPhaseEnter,
    CircuitStreamPhaseLeave,
    // Fast native stream sink suite
    FastMakeStreamSink,
    FastSinkEmit,
    FastSinkFlush,
    FastSinkCount,
    FastSinkEmitReg,
    FastSinkCloseTrace,
    FastSinkEmitRegBits,
    FastSinkReport,
    FastSinkPhaseEnter,
    FastSinkPhaseLeave,
    // Direct gate-*! & w-*! native dispatchers (zero-frame fast path when FastSink active)
    FastGateX,
    FastGateZ,
    FastGateCx,
    FastGateCz,
    FastGateCcx,
    FastGateCcz,
    FastGateR,
    FastGateHmr,
    FastGateXIf,
    FastGateZIf,
    FastGateCxIf,
    FastGateCzIf,
    FastGateCcxIf,
    FastGateCczIf,
    FastGateBitInvert,
    FastGateBitStore0,
    FastGateBitStore1,
    FastGatePushCond,
    FastGatePopCond,
    FastAlloc,
    FastFree,
    FastReacquire,
    FastWX,
    FastWZ,
    FastWCx,
    FastWCz,
    FastWCcx,
    FastWCcz,
    FastWHmr,
    FastWXIf,
    FastWZIf,
    FastWCxIf,
    FastWCzIf,
    FastWEqP,
    FastWSwap,
    FastWCSwap,
    FastWSlice,
    FastWAppend,
    FastWAppendWire,
    FastLfWMem,
    FastLfWRem,
    FastLfLinXor,
    FastLfLinXorInto,
    FastPpStreaming,
    FastPpAllocBit,
    FastPpFreeBit,
    FastWAllocWire,
    FastWFreeWire,
    FastWCxAll,
    FastWXAll,
    FastWCxPairs,
    FastWAndEraseKeep,
    FastLfLinFoldPivot,
    FastLfLinAnd,
    FastLfLinAndErase,
    FastLfLinMaj,
    FastLfLinMajErase,
    FastLfLinCzIf,
}

#[derive(Clone, Copy, Debug)]
pub struct UpvalSpec {
    pub is_local: bool,
    pub index: u16,
}

#[derive(Clone, Debug)]
pub struct Proto {
    pub name: String,
    pub arity: u16,
    pub has_rest: bool,
    pub n_locals: u16,
    pub code: Vec<OpCode>,
    pub consts: Vec<Value>,
    pub protos: Vec<Rc<Proto>>,
    pub upvals: Vec<UpvalSpec>,
}

#[derive(Clone, Debug)]
pub struct Closure {
    pub proto: Rc<Proto>,
    pub upvals: Vec<Value>,
}

#[derive(Clone, Copy, Debug)]
pub enum OpCode {
    Const(u16),
    Nil,
    True,
    False,
    Void,
    Int(i32),
    Pop,
    Dup,

    GetLocal(u16),
    SetLocal(u16),
    BoxLocal(u16),
    GetLocalBoxed(u16),
    SetLocalBoxed(u16),

    GetUpval(u16),
    GetUpvalBoxed(u16),
    SetUpvalBoxed(u16),

    GetGlobal(u16),
    SetGlobal(u16),

    MakeClosure(u16),

    Jump(u32),
    JumpIfFalse(u32),
    JumpIfFalseKeep(u32),
    JumpIfTrueKeep(u32),

    Call(u16),
    TailCall(u16),
    CallGlobal(u16, u16),
    TailCallGlobal(u16, u16),
    Return,

    PushHandler(u32),
    PopHandler,
    Reraise,

    // Specialized fast opcodes
    Add2,
    Sub2,
    Mul2,
    Add1,
    Sub1,
    Lt2,
    Le2,
    NumEq2,
    Gt2,
    Ge2,
    Not,
    NullP,
    PairP,
    EqP,
    Car,
    Cdr,
    Cons,
    VecRef,
    VecSet,
    VecLen,
    HashRef2,
    HashSet,
    HashExists,
    Quotient2,
    Remainder2,
    Modulo2,
    Cadr,
    Caddr,
    Cddr,
    Min2,
    Max2,
    OddP,
}

#[derive(Clone)]
pub enum Value {
    Unbound,
    Nil,
    Void,
    Bool(bool),
    Int(i64),
    BigInt(Rc<BigInt>),
    Float(f64),
    Sym(SymbolId),
    Str(Rc<String>),
    Char(char),
    Wire(SymbolId, u32),
    Pair(Rc<RefCell<(Value, Value)>>),
    Vec(Rc<RefCell<Vec<Value>>>),
    HashTable(Rc<RefCell<HashMap<HashKey, Value>>>),
    Cell(Rc<RefCell<Value>>),
    Closure(Rc<Closure>),
    NativeFn(NativeFnId),
}

impl Value {
    #[inline]
    pub fn cons(a: Value, b: Value) -> Value {
        if let (Value::Sym(s), Value::Int(i)) = (&a, &b) {
            if *i >= 0 && *i <= u32::MAX as i64 {
                return Value::Wire(*s, *i as u32);
            }
        }
        Value::Pair(Rc::new(RefCell::new((a, b))))
    }

    #[inline]
    pub fn is_truthy(&self) -> bool {
        !matches!(self, Value::Bool(false))
    }

    pub fn type_name(&self) -> &'static str {
        match self {
            Value::Unbound => "unbound",
            Value::Nil => "nil",
            Value::Void => "void",
            Value::Bool(_) => "boolean",
            Value::Int(_) | Value::BigInt(_) => "integer",
            Value::Float(_) => "float",
            Value::Sym(_) => "symbol",
            Value::Str(_) => "string",
            Value::Char(_) => "char",
            Value::Wire(_, _) | Value::Pair(_) => "pair",
            Value::Vec(_) => "vector",
            Value::HashTable(_) => "hash-table",
            Value::Cell(_) => "cell",
            Value::Closure(_) | Value::NativeFn(_) => "procedure",
        }
    }

    pub fn eq_p(&self, other: &Value) -> bool {
        match (self, other) {
            (Value::Nil, Value::Nil) => true,
            (Value::Void, Value::Void) => true,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::BigInt(a), Value::BigInt(b)) => a == b,
            (Value::Sym(a), Value::Sym(b)) => a == b,
            (Value::Char(a), Value::Char(b)) => a == b,
            (Value::NativeFn(a), Value::NativeFn(b)) => a == b,
            (Value::Wire(s1, i1), Value::Wire(s2, i2)) => s1 == s2 && i1 == i2,
            (Value::Pair(a), Value::Pair(b)) => Rc::ptr_eq(a, b),
            (Value::Vec(a), Value::Vec(b)) => Rc::ptr_eq(a, b),
            (Value::HashTable(a), Value::HashTable(b)) => Rc::ptr_eq(a, b),
            (Value::Closure(a), Value::Closure(b)) => Rc::ptr_eq(a, b),
            (Value::Str(a), Value::Str(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }

    pub fn eqv_p(&self, other: &Value) -> bool {
        match (self, other) {
            (Value::Float(a), Value::Float(b)) => a == b,
            _ => self.eq_p(other),
        }
    }

    pub fn equal_p(&self, other: &Value) -> bool {
        match (self, other) {
            (Value::Nil, Value::Nil) => true,
            (Value::Void, Value::Void) => true,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::BigInt(a), Value::BigInt(b)) => a == b,
            (Value::Float(a), Value::Float(b)) => a == b,
            (Value::Sym(a), Value::Sym(b)) => a == b,
            (Value::Char(a), Value::Char(b)) => a == b,
            (Value::Str(a), Value::Str(b)) => **a == **b,
            (Value::NativeFn(a), Value::NativeFn(b)) => a == b,
            (Value::Wire(s1, i1), Value::Wire(s2, i2)) => s1 == s2 && i1 == i2,
            (Value::Wire(s, i), Value::Pair(p)) | (Value::Pair(p), Value::Wire(s, i)) => {
                let b = p.borrow();
                matches!((&b.0, &b.1), (Value::Sym(ps), Value::Int(pi)) if ps == s && *pi == *i as i64)
            }
            (Value::Pair(a), Value::Pair(b)) => {
                if Rc::ptr_eq(a, b) {
                    return true;
                }
                let ba = a.borrow();
                let bb = b.borrow();
                ba.0.equal_p(&bb.0) && ba.1.equal_p(&bb.1)
            }
            (Value::Vec(a), Value::Vec(b)) => {
                if Rc::ptr_eq(a, b) {
                    return true;
                }
                let va = a.borrow();
                let vb = b.borrow();
                va.len() == vb.len() && va.iter().zip(vb.iter()).all(|(x, y)| x.equal_p(y))
            }
            (Value::HashTable(a), Value::HashTable(b)) => Rc::ptr_eq(a, b),
            (Value::Closure(a), Value::Closure(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }

    pub fn display_str(&self, interner: &Interner, write_mode: bool) -> String {
        match self {
            Value::Unbound => "#<unbound>".to_string(),
            Value::Nil => "()".to_string(),
            Value::Void => "#<void>".to_string(),
            Value::Bool(true) => "#t".to_string(),
            Value::Bool(false) => "#f".to_string(),
            Value::Int(i) => i.to_string(),
            Value::BigInt(b) => b.to_string(),
            Value::Float(f) => format!("{f}"),
            Value::Sym(s) => interner.resolve(*s).to_string(),
            Value::Str(s) => {
                if write_mode {
                    format!("{:?}", s.as_str())
                } else {
                    (**s).clone()
                }
            }
            Value::Char(c) => {
                if write_mode {
                    format!("#\\{c}")
                } else {
                    c.to_string()
                }
            }
            Value::Wire(s, i) => format!("({} . {})", interner.resolve(*s), i),
            Value::Pair(_) => {
                let mut out = String::from("(");
                let mut cur = self.clone();
                let mut first = true;
                while let Value::Pair(p) = cur {
                    if !first {
                        out.push(' ');
                    }
                    first = false;
                    let (car, cdr) = {
                        let b = p.borrow();
                        (b.0.clone(), b.1.clone())
                    };
                    out.push_str(&car.display_str(interner, write_mode));
                    cur = cdr;
                }
                if !matches!(cur, Value::Nil) {
                    out.push_str(" . ");
                    out.push_str(&cur.display_str(interner, write_mode));
                }
                out.push(')');
                out
            }
            Value::Vec(v) => {
                let mut out = String::from("#(");
                let vb = v.borrow();
                for (i, elem) in vb.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    out.push_str(&elem.display_str(interner, write_mode));
                }
                out.push(')');
                out
            }
            Value::HashTable(_) => "#<hash-table>".to_string(),
            Value::Cell(_) => "#<cell>".to_string(),
            Value::Closure(c) => format!("#<closure {}>", c.proto.name),
            Value::NativeFn(id) => format!("#<native {id:?}>"),
        }
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Unbound => write!(f, "Unbound"),
            Value::Nil => write!(f, "Nil"),
            Value::Void => write!(f, "Void"),
            Value::Bool(b) => write!(f, "Bool({b})"),
            Value::Int(i) => write!(f, "Int({i})"),
            Value::BigInt(b) => write!(f, "BigInt({b})"),
            Value::Float(x) => write!(f, "Float({x})"),
            Value::Sym(s) => write!(f, "Sym({})", s.0),
            Value::Str(s) => write!(f, "Str({s:?})"),
            Value::Char(c) => write!(f, "Char({c:?})"),
            Value::Wire(s, i) => write!(f, "Wire({}, {i})", s.0),
            Value::Pair(_) => write!(f, "Pair(...)"),
            Value::Vec(v) => write!(f, "Vec(len={})", v.borrow().len()),
            Value::HashTable(h) => write!(f, "HashTable(len={})", h.borrow().len()),
            Value::Cell(_) => write!(f, "Cell(...)"),
            Value::Closure(c) => write!(f, "Closure({})", c.proto.name),
            Value::NativeFn(id) => write!(f, "NativeFn({id:?})"),
        }
    }
}
