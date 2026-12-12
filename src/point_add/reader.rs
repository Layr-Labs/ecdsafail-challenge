use std::cell::RefCell;
use std::rc::Rc;

use super::value::{BigInt, Interner, SymbolId, Value};

#[derive(Clone, Debug)]
pub enum Sexp {
    Nil,
    Bool(bool),
    Int(i64),
    BigInt(BigInt),
    Float(f64),
    Str(String),
    Char(char),
    Sym(SymbolId),
    Pair(Box<Sexp>, Box<Sexp>),
    Vec(Vec<Sexp>),
}

impl Sexp {
    /// Convert a parsed datum (inside `quote` or a self-evaluating vector) to a runtime `Value`.
    pub fn to_value(&self) -> Value {
        match self {
            Sexp::Nil => Value::Nil,
            Sexp::Bool(b) => Value::Bool(*b),
            Sexp::Int(i) => Value::Int(*i),
            Sexp::BigInt(b) => b.clone().into_value(),
            Sexp::Float(f) => Value::Float(*f),
            Sexp::Str(s) => Value::Str(Rc::new(s.clone())),
            Sexp::Char(c) => Value::Char(*c),
            Sexp::Sym(id) => Value::Sym(*id),
            Sexp::Pair(a, b) => Value::cons(a.to_value(), b.to_value()),
            Sexp::Vec(items) => {
                let v: Vec<Value> = items.iter().map(|e| e.to_value()).collect();
                Value::Vec(Rc::new(RefCell::new(v)))
            }
        }
    }

    pub fn as_sym(&self) -> Option<SymbolId> {
        if let Sexp::Sym(id) = self {
            Some(*id)
        } else {
            None
        }
    }

    pub fn to_proper_list(&self) -> Option<Vec<&Sexp>> {
        let mut out = Vec::new();
        let mut cur = self;
        loop {
            match cur {
                Sexp::Nil => return Some(out),
                Sexp::Pair(a, b) => {
                    out.push(a.as_ref());
                    cur = b.as_ref();
                }
                _ => return None,
            }
        }
    }
}

struct Parser<'a> {
    src: &'a [u8],
    pos: usize,
    sym_quote: SymbolId,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str, interner: &mut Interner) -> Self {
        let sym_quote = interner.intern("quote");
        Self {
            src: src.as_bytes(),
            pos: 0,
            sym_quote,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.src.len() {
            match self.src[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                b';' => {
                    while self.pos < self.src.len() && self.src[self.pos] != b'\n' {
                        self.pos += 1;
                    }
                }
                b'#' if self.pos + 1 < self.src.len() && self.src[self.pos + 1] == b'|' => {
                    self.pos += 2;
                    let mut depth = 1usize;
                    while self.pos + 1 < self.src.len() && depth > 0 {
                        if self.src[self.pos] == b'#' && self.src[self.pos + 1] == b'|' {
                            depth += 1;
                            self.pos += 2;
                        } else if self.src[self.pos] == b'|' && self.src[self.pos + 1] == b'#' {
                            depth -= 1;
                            self.pos += 2;
                        } else {
                            self.pos += 1;
                        }
                    }
                }
                _ => break,
            }
        }
    }

    fn is_delim(b: u8) -> bool {
        matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b'[' | b']' | b'"' | b';')
    }

    fn read_atom_str(&mut self) -> &'a str {
        let start = self.pos;
        while self.pos < self.src.len() && !Self::is_delim(self.src[self.pos]) {
            self.pos += 1;
        }
        std::str::from_utf8(&self.src[start..self.pos]).unwrap()
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.pos += 1; // skip opening '"'
        let mut out = String::new();
        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                if self.pos >= self.src.len() {
                    return Err("unterminated string escape".to_string());
                }
                let esc = self.src[self.pos];
                self.pos += 1;
                match esc {
                    b'n' => out.push('\n'),
                    b't' => out.push('\t'),
                    b'r' => out.push('\r'),
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'0' => out.push('\0'),
                    other => out.push(other as char),
                }
            } else if b < 0x80 {
                out.push(b as char);
            } else {
                // Multi-byte UTF-8 sequence
                let start = self.pos - 1;
                let rest = std::str::from_utf8(&self.src[start..])
                    .map_err(|e| format!("invalid utf-8 in string: {e}"))?;
                let ch = rest.chars().next().unwrap();
                out.push(ch);
                self.pos = start + ch.len_utf8();
            }
        }
        Err("unterminated string literal".to_string())
    }

    fn parse_list(&mut self, interner: &mut Interner, close: u8) -> Result<Sexp, String> {
        let mut elems: Vec<Sexp> = Vec::new();
        loop {
            self.skip_ws();
            if self.pos >= self.src.len() {
                return Err("unterminated list".to_string());
            }
            if self.src[self.pos] == close {
                self.pos += 1;
                let mut acc = Sexp::Nil;
                for item in elems.into_iter().rev() {
                    acc = Sexp::Pair(Box::new(item), Box::new(acc));
                }
                return Ok(acc);
            }
            // Check for dotted pair separator '.'
            if self.src[self.pos] == b'.'
                && (self.pos + 1 >= self.src.len() || Self::is_delim(self.src[self.pos + 1]))
            {
                self.pos += 1;
                let tail = self.parse_one(interner)?;
                self.skip_ws();
                if self.pos >= self.src.len() || self.src[self.pos] != close {
                    return Err("expected ')' after dotted pair cdr".to_string());
                }
                self.pos += 1;
                let mut acc = tail;
                for item in elems.into_iter().rev() {
                    acc = Sexp::Pair(Box::new(item), Box::new(acc));
                }
                return Ok(acc);
            }
            elems.push(self.parse_one(interner)?);
        }
    }

    fn parse_vector(&mut self, interner: &mut Interner) -> Result<Sexp, String> {
        let mut elems = Vec::new();
        loop {
            self.skip_ws();
            if self.pos >= self.src.len() {
                return Err("unterminated vector literal".to_string());
            }
            if self.src[self.pos] == b')' {
                self.pos += 1;
                return Ok(Sexp::Vec(elems));
            }
            elems.push(self.parse_one(interner)?);
        }
    }

    fn parse_one(&mut self, interner: &mut Interner) -> Result<Sexp, String> {
        self.skip_ws();
        if self.pos >= self.src.len() {
            return Err("unexpected EOF".to_string());
        }
        match self.src[self.pos] {
            b'(' => {
                self.pos += 1;
                self.parse_list(interner, b')')
            }
            b'[' => {
                self.pos += 1;
                self.parse_list(interner, b']')
            }
            b'"' => Ok(Sexp::Str(self.parse_string()?)),
            b'\'' => {
                self.pos += 1;
                let inner = self.parse_one(interner)?;
                Ok(Sexp::Pair(
                    Box::new(Sexp::Sym(self.sym_quote)),
                    Box::new(Sexp::Pair(Box::new(inner), Box::new(Sexp::Nil))),
                ))
            }
            b'#' => {
                self.pos += 1;
                if self.pos >= self.src.len() {
                    return Err("unexpected EOF after '#'".to_string());
                }
                if self.src[self.pos] == b'(' {
                    self.pos += 1;
                    return self.parse_vector(interner);
                }
                if self.src[self.pos] == b'\\' {
                    self.pos += 1;
                    if self.pos >= self.src.len() {
                        return Err("unexpected EOF in character literal".to_string());
                    }
                    let start = self.pos;
                    let b0 = self.src[self.pos];
                    if b0.is_ascii_alphabetic()
                        && self.pos + 1 < self.src.len()
                        && !Self::is_delim(self.src[self.pos + 1])
                    {
                        let name = self.read_atom_str();
                        let ch = match name.to_ascii_lowercase().as_str() {
                            "space" => ' ',
                            "newline" => '\n',
                            "tab" => '\t',
                            "return" => '\r',
                            "nul" | "null" => '\0',
                            "alarm" => '\x07',
                            "backspace" => '\x08',
                            "delete" => '\x7f',
                            "escape" => '\x1b',
                            _ => return Err(format!("unknown char literal: #\\{name}")),
                        };
                        return Ok(Sexp::Char(ch));
                    }
                    if b0 < 0x80 {
                        self.pos += 1;
                        return Ok(Sexp::Char(b0 as char));
                    }
                    let rest = std::str::from_utf8(&self.src[start..])
                        .map_err(|e| format!("invalid utf-8 in char literal: {e}"))?;
                    let ch = rest.chars().next().unwrap();
                    self.pos = start + ch.len_utf8();
                    return Ok(Sexp::Char(ch));
                }
                let tok = self.read_atom_str();
                match tok {
                    "t" | "true" => Ok(Sexp::Bool(true)),
                    "f" | "false" => Ok(Sexp::Bool(false)),
                    _ if tok.starts_with('x') || tok.starts_with('X') => {
                        parse_radix_int(&tok[1..], 16)
                    }
                    _ if tok.starts_with('b') || tok.starts_with('B') => {
                        parse_radix_int(&tok[1..], 2)
                    }
                    _ if tok.starts_with('o') || tok.starts_with('O') => {
                        parse_radix_int(&tok[1..], 8)
                    }
                    _ => Err(format!("unsupported # literal: #{tok}")),
                }
            }
            b')' | b']' => Err(format!("unexpected closing delimiter at byte {}", self.pos)),
            _ => {
                let tok = self.read_atom_str();
                if let Some(num) = try_parse_number(tok) {
                    Ok(num)
                } else {
                    Ok(Sexp::Sym(interner.intern(tok)))
                }
            }
        }
    }
}

fn parse_radix_int(s: &str, radix: u64) -> Result<Sexp, String> {
    if let Ok(v) = i64::from_str_radix(s, radix as u32) {
        return Ok(Sexp::Int(v));
    }
    let bi = BigInt::from_str_radix(s, radix)?;
    if let Some(v) = bi.to_i64() {
        Ok(Sexp::Int(v))
    } else {
        Ok(Sexp::BigInt(bi))
    }
}

pub fn try_parse_number(s: &str) -> Option<Sexp> {
    let bytes = s.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let mut idx = 0;
    if bytes[0] == b'+' || bytes[0] == b'-' {
        idx = 1;
        if idx >= bytes.len() {
            return None;
        }
    }
    // Check pure integer
    if bytes[idx..].iter().all(|b| b.is_ascii_digit()) {
        if let Ok(v) = s.parse::<i64>() {
            return Some(Sexp::Int(v));
        }
        if let Ok(bi) = BigInt::from_str_radix(s, 10) {
            return if let Some(v) = bi.to_i64() {
                Some(Sexp::Int(v))
            } else {
                Some(Sexp::BigInt(bi))
            };
        }
        return None;
    }
    // Check float: digits with '.' and/or exponent 'e'/'E' (must start with digit or '.')
    let first = bytes[idx];
    if !(first.is_ascii_digit() || first == b'.') {
        return None;
    }
    if !bytes[idx..].iter().any(|b| b.is_ascii_digit()) {
        return None;
    }
    if bytes[idx..]
        .iter()
        .all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-'))
    {
        if let Ok(f) = s.parse::<f64>() {
            if f.is_finite() {
                return Some(Sexp::Float(f));
            }
        }
    }
    None
}

pub fn parse_all(src: &str, interner: &mut Interner) -> Result<Vec<Sexp>, String> {
    let mut p = Parser::new(src, interner);
    let mut forms = Vec::new();
    loop {
        p.skip_ws();
        if p.pos >= p.src.len() {
            break;
        }
        forms.push(p.parse_one(interner)?);
    }
    Ok(forms)
}
