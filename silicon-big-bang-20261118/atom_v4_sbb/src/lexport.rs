//! `lean4export` NDJSON (format 3.1.0) -> `ix_common::env::Env`.
//!
//! A strict Rust port of `external/ix/Ix/LeanExport.lean` (the reader `ix compile-export` uses). Nothing read here is
//! trusted: the compiled environment is checked downstream by the Ix kernel (atom-emit) and the v4 checker.
//! `#![forbid(unsafe_code)]` crate, no floating point.

use crate::json::{self, Json};
use bignat::Nat;
use ix_common::env::{
    AxiomVal, BinderInfo, ConstantInfo, ConstantVal, ConstructorVal, DataValue, DefinitionSafety, DefinitionVal, Env, Expr,
    InductiveVal, Int, Level, Literal, Name, OpaqueVal, QuotKind, QuotVal, RecursorRule, RecursorVal, ReducibilityHints,
    TheoremVal,
};
use std::collections::HashSet;
use std::io::BufRead;

#[allow(dead_code)]
pub struct Imported {
    pub format_version: String,
    pub lean_version: String,
    pub lean_githash: String,
    pub exporter_version: String,
    /// (name, constant) in export order.
    pub constants: Vec<(Name, ConstantInfo)>,
    pub dropped_syntax_mdata: u64,
    pub lines: u64,
}

type R<T> = Result<T, String>;

struct State {
    meta: bool,
    names: Vec<Name>,
    levels: Vec<Level>,
    exprs: Vec<Expr>,
    constants: Vec<(Name, ConstantInfo)>,
    declared: HashSet<Name>,
    dropped: u64,
    lean_version: String,
    lean_githash: String,
    exporter_version: String,
    format_version: String,
}

/// Decimal text -> little-endian bytes (no `u64` limit, no floats).
fn dec_to_le(s: &str) -> R<Vec<u8>> {
    if s.is_empty() || !s.bytes().all(|c| c.is_ascii_digit()) || (s.len() > 1 && s.starts_with('0')) {
        return Err(format!("not a canonical decimal numeral: {}", &s[..s.len().min(40)]));
    }
    let mut limbs: Vec<u32> = vec![0];
    for c in s.bytes() {
        let mut carry = u64::from(c - b'0');
        for l in limbs.iter_mut() {
            let v = u64::from(*l) * 10 + carry;
            *l = (v & 0xFFFF_FFFF) as u32;
            carry = v >> 32;
        }
        if carry != 0 {
            limbs.push(carry as u32);
        }
    }
    let mut out: Vec<u8> = limbs.iter().flat_map(|l| l.to_le_bytes()).collect();
    while out.last() == Some(&0) {
        out.pop();
    }
    Ok(out)
}

fn nat_of(j: &Json, what: &str) -> R<Nat> {
    match j {
        Json::Num(s) => Ok(Nat::from_le_bytes(&dec_to_le(s).map_err(|e| format!("{what}: {e}"))?)),
        _ => Err(format!("{what}: natural number expected")),
    }
}
fn usize_of(j: &Json, what: &str) -> R<usize> {
    let v = j.as_u64().ok_or_else(|| format!("{what}: natural number expected"))?;
    usize::try_from(v).map_err(|e| format!("{what}: {e}"))
}
fn str_of<'a>(j: &'a Json, what: &str) -> R<&'a str> {
    j.as_str().ok_or_else(|| format!("{what}: string expected"))
}
fn bool_of(j: &Json, what: &str) -> R<bool> {
    match j {
        Json::Bool(b) => Ok(*b),
        _ => Err(format!("{what}: bool expected")),
    }
}
fn arr_of<'a>(j: &'a Json, what: &str) -> R<&'a [Json]> {
    j.as_arr().ok_or_else(|| format!("{what}: array expected"))
}

/// An object with exactly `keys` (any order); returns the values in `keys` order.
fn fields<'a>(what: &str, j: &'a Json, keys: &[&str]) -> R<Vec<&'a Json>> {
    let Json::Obj(kv) = j else { return Err(format!("{what}: object expected")) };
    if kv.len() != keys.len() {
        return Err(format!("{what}: expected the fields {keys:?}, found {:?}", kv.iter().map(|(k, _)| k).collect::<Vec<_>>()));
    }
    keys.iter()
        .map(|k| j.get(k).ok_or_else(|| format!("{what}: expected the fields {keys:?}, missing {k}")))
        .collect()
}

fn sole_field<'a>(what: &str, j: &'a Json) -> R<(&'a str, &'a Json)> {
    let Json::Obj(kv) = j else { return Err(format!("{what}: object expected")) };
    if kv.len() != 1 {
        return Err(format!("{what}: expected one field, found {}", kv.len()));
    }
    Ok((kv[0].0.as_str(), &kv[0].1))
}

impl State {
    fn name(&self, j: &Json, what: &str) -> R<Name> {
        let i = usize_of(j, what)?;
        self.names.get(i).cloned().ok_or_else(|| format!("{what}: name {i} is not defined yet"))
    }
    fn level(&self, j: &Json, what: &str) -> R<Level> {
        let i = usize_of(j, what)?;
        self.levels.get(i).cloned().ok_or_else(|| format!("{what}: level {i} is not defined yet"))
    }
    fn expr(&self, j: &Json, what: &str) -> R<Expr> {
        let i = usize_of(j, what)?;
        self.exprs.get(i).cloned().ok_or_else(|| format!("{what}: expression {i} is not defined yet"))
    }
    fn name_list(&self, j: &Json, what: &str) -> R<Vec<Name>> {
        arr_of(j, what)?.iter().map(|x| self.name(x, what)).collect()
    }
    fn level_list(&self, j: &Json, what: &str) -> R<Vec<Level>> {
        arr_of(j, what)?.iter().map(|x| self.level(x, what)).collect()
    }
    fn declare(&mut self, name: Name, ci: ConstantInfo) -> R<()> {
        if !self.declared.insert(name.clone()) {
            return Err(format!("{} is declared twice", name.pretty()));
        }
        self.constants.push((name, ci));
        Ok(())
    }
}

/// An indexed record (`in`/`il`/`ie`): the index must be the next one; returns the sole other field.
fn indexed<'a>(what: &str, j: &'a Json, idx: &str, expected: usize) -> R<(String, Json)> {
    let Json::Obj(kv) = j else { return Err(format!("{what}: object expected")) };
    let i = j.get(idx).ok_or_else(|| format!("{what}: no {idx} field"))?;
    let n = usize_of(i, what)?;
    if n != expected {
        return Err(format!("{what}: index {n} out of sequence, expected {expected}"));
    }
    let rest: Vec<(String, Json)> = kv.iter().filter(|(k, _)| k != idx).cloned().collect();
    let rest = Json::Obj(rest);
    let (t, b) = sole_field(what, &rest)?;
    Ok((t.to_string(), b.clone()))
}

fn skip_space(cs: &[char]) -> &[char] {
    let mut i = 0;
    while i < cs.len() && cs[i].is_whitespace() {
        i += 1;
    }
    &cs[i..]
}

/// A back-quoted name literal (plain dotted components only); anything else is reported as unreadable.
fn name_repr(s: &str) -> Option<Name> {
    let s = s.trim();
    let s = s.strip_prefix('(').and_then(|t| t.strip_suffix(')')).unwrap_or(s).trim();
    let lit = s.strip_prefix('`')?;
    if lit.contains('«') || lit.contains('»') || lit.is_empty() {
        return None;
    }
    let mut n = Name::anon();
    for c in lit.split('.') {
        if c.is_empty() {
            return None;
        }
        n = Name::str(n, c.to_string());
    }
    Some(n)
}

fn unescape_str_lit(s: &str) -> Option<String> {
    let s = s.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::new();
    let cs: Vec<char> = s.chars().collect();
    let mut i = 0;
    while i < cs.len() {
        if cs[i] == '\\' {
            i += 1;
            match *cs.get(i)? {
                'n' => out.push('\n'),
                't' => out.push('\t'),
                'r' => out.push('\r'),
                '\\' => out.push('\\'),
                '"' => out.push('"'),
                '\'' => out.push('\''),
                _ => return None,
            }
        } else {
            out.push(cs[i]);
        }
        i += 1;
    }
    Some(out)
}

/// `Some(value)` for a readable data value, `None` when dropped (syntax values and unreadable shapes).
fn data_value(s: &str) -> Option<DataValue> {
    let rest = |pre: &str| -> Option<String> {
        if s.starts_with(&format!("{pre} ")) || s.starts_with(&format!("{pre}\n")) {
            let cs: Vec<char> = s[pre.len()..].chars().collect();
            Some(skip_space(&cs).iter().collect())
        } else {
            None
        }
    };
    if let Some(r) = rest("Lean.DataValue.ofBool") {
        return match r.as_str() {
            "true" => Some(DataValue::OfBool(true)),
            "false" => Some(DataValue::OfBool(false)),
            _ => None,
        };
    }
    if let Some(r) = rest("Lean.DataValue.ofNat") {
        let b = dec_to_le(r.trim()).ok()?;
        return Some(DataValue::OfNat(Nat::from_le_bytes(&b)));
    }
    if let Some(r) = rest("Lean.DataValue.ofInt") {
        let r = r.trim();
        let r = r.strip_prefix('(').and_then(|t| t.strip_suffix(')')).unwrap_or(r).trim();
        return if let Some(m) = r.strip_prefix('-') {
            let b = dec_to_le(m).ok()?;
            let n = Nat::from_le_bytes(&b);
            // Int.negSucc k = -(k+1): k = m - 1 (m >= 1)
            let nz = !b.is_empty();
            if !nz {
                return None;
            }
            let mut v = b.clone();
            for x in v.iter_mut() {
                if *x == 0 {
                    *x = 0xFF;
                } else {
                    *x -= 1;
                    break;
                }
            }
            while v.last() == Some(&0) {
                v.pop();
            }
            let _ = n;
            Some(DataValue::OfInt(Int::NegSucc(Nat::from_le_bytes(&v))))
        } else {
            let b = dec_to_le(r).ok()?;
            Some(DataValue::OfInt(Int::OfNat(Nat::from_le_bytes(&b))))
        };
    }
    if let Some(r) = rest("Lean.DataValue.ofString") {
        return unescape_str_lit(r.trim()).map(DataValue::OfString);
    }
    if let Some(r) = rest("Lean.DataValue.ofName") {
        return name_repr(&r).map(DataValue::OfName);
    }
    None
}

fn parse_name_key(k: &str) -> Option<Name> {
    if k.is_empty() || k.contains('«') {
        return None;
    }
    let mut n = Name::anon();
    for c in k.split('.') {
        if c.is_empty() {
            return None;
        }
        n = Name::str(n, c.to_string());
    }
    Some(n)
}

fn binder_info(j: &Json) -> R<BinderInfo> {
    match str_of(j, "binderInfo")? {
        "default" => Ok(BinderInfo::Default),
        "implicit" => Ok(BinderInfo::Implicit),
        "strictImplicit" => Ok(BinderInfo::StrictImplicit),
        "instImplicit" => Ok(BinderInfo::InstImplicit),
        o => Err(format!("binderInfo: unknown value {o}")),
    }
}

fn hints(j: &Json) -> R<ReducibilityHints> {
    match j {
        Json::Str(s) if s == "opaque" => Ok(ReducibilityHints::Opaque),
        Json::Str(s) if s == "abbrev" => Ok(ReducibilityHints::Abbrev),
        _ => {
            let f = fields("hints", j, &["regular"])?;
            let n = f[0].as_u64().ok_or("hints.regular: nat expected")?;
            Ok(ReducibilityHints::Regular(u32::try_from(n).map_err(|_| format!("hints.regular: {n} is out of range"))?))
        }
    }
}

fn safety(j: &Json) -> R<DefinitionSafety> {
    match str_of(j, "safety")? {
        "safe" => Ok(DefinitionSafety::Safe),
        "unsafe" => Ok(DefinitionSafety::Unsafe),
        "partial" => Ok(DefinitionSafety::Partial),
        o => Err(format!("safety: unknown value {o}")),
    }
}

fn quot_kind(j: &Json) -> R<QuotKind> {
    match str_of(j, "quot.kind")? {
        "type" => Ok(QuotKind::Type),
        "ctor" => Ok(QuotKind::Ctor),
        "lift" => Ok(QuotKind::Lift),
        "ind" => Ok(QuotKind::Ind),
        o => Err(format!("quot.kind: unknown value {o}")),
    }
}

impl State {
    fn name_record(&mut self, j: &Json) -> R<()> {
        let (tag, body) = indexed("name", j, "in", self.names.len())?;
        let n = match tag.as_str() {
            "str" => {
                let f = fields("name.str", &body, &["pre", "str"])?;
                Name::str(self.name(f[0], "name.str")?, str_of(f[1], "name.str")?.to_string())
            }
            "num" => {
                let f = fields("name.num", &body, &["pre", "i"])?;
                Name::num(self.name(f[0], "name.num")?, nat_of(f[1], "name.num")?)
            }
            o => return Err(format!("name: unknown kind {o}")),
        };
        self.names.push(n);
        Ok(())
    }

    fn level_record(&mut self, j: &Json) -> R<()> {
        let (tag, body) = indexed("level", j, "il", self.levels.len())?;
        let pair = |what: &str| -> R<(Level, Level)> {
            let a = arr_of(&body, what)?;
            if a.len() != 2 {
                return Err(format!("{what}: expected two levels"));
            }
            Ok((self.level(&a[0], what)?, self.level(&a[1], what)?))
        };
        let l = match tag.as_str() {
            "succ" => Level::succ(self.level(&body, "level.succ")?),
            "max" => {
                let (a, b) = pair("level.max")?;
                Level::max(a, b)
            }
            "imax" => {
                let (a, b) = pair("level.imax")?;
                Level::imax(a, b)
            }
            "param" => Level::param(self.name(&body, "level.param")?),
            o => return Err(format!("level: unknown kind {o}")),
        };
        self.levels.push(l);
        Ok(())
    }

    fn expr_record(&mut self, j: &Json) -> R<()> {
        let (tag, body) = indexed("expression", j, "ie", self.exprs.len())?;
        let e = match tag.as_str() {
            "bvar" => Expr::bvar(nat_of(&body, "bvar")?),
            "sort" => Expr::sort(self.level(&body, "sort")?),
            "const" => {
                let f = fields("const", &body, &["name", "us"])?;
                Expr::cnst(self.name(f[0], "const")?, self.level_list(f[1], "const")?)
            }
            "app" => {
                let f = fields("app", &body, &["fn", "arg"])?;
                Expr::app(self.expr(f[0], "app")?, self.expr(f[1], "app")?)
            }
            "lam" => {
                let f = fields("lam", &body, &["name", "type", "body", "binderInfo"])?;
                Expr::lam(self.name(f[0], "lam")?, self.expr(f[1], "lam")?, self.expr(f[2], "lam")?, binder_info(f[3])?)
            }
            "forallE" => {
                let f = fields("forallE", &body, &["name", "type", "body", "binderInfo"])?;
                Expr::all(self.name(f[0], "forallE")?, self.expr(f[1], "forallE")?, self.expr(f[2], "forallE")?, binder_info(f[3])?)
            }
            "letE" => {
                let f = fields("letE", &body, &["name", "type", "value", "body", "nondep"])?;
                Expr::letE(
                    self.name(f[0], "letE")?,
                    self.expr(f[1], "letE")?,
                    self.expr(f[2], "letE")?,
                    self.expr(f[3], "letE")?,
                    bool_of(f[4], "letE")?,
                )
            }
            "proj" => {
                let f = fields("proj", &body, &["typeName", "idx", "struct"])?;
                Expr::proj(self.name(f[0], "proj")?, nat_of(f[1], "proj")?, self.expr(f[2], "proj")?)
            }
            "natVal" => Expr::lit(Literal::NatVal(Nat::from_le_bytes(&dec_to_le(str_of(&body, "natVal")?)?))),
            "strVal" => Expr::lit(Literal::StrVal(str_of(&body, "strVal")?.to_string())),
            "mdata" => {
                let f = fields("mdata", &body, &["data", "expr"])?;
                let Json::Obj(kvs) = f[0] else { return Err("mdata data: object expected".into()) };
                let mut entries: Vec<(Name, DataValue)> = Vec::new();
                for (k, v) in kvs {
                    let key = parse_name_key(k).ok_or_else(|| format!("mdata key does not read back: {k}"))?;
                    match data_value(str_of(v, "mdata value")?) {
                        Some(dv) => entries.push((key, dv)),
                        None => self.dropped += 1,
                    }
                }
                Expr::mdata(entries, self.expr(f[1], "mdata")?)
            }
            o => return Err(format!("expression: unknown kind {o}")),
        };
        self.exprs.push(e);
        Ok(())
    }

    fn cval(&self, name: &Json, lps: &Json, ty: &Json, w: &str) -> R<(Name, ConstantVal)> {
        let n = self.name(name, w)?;
        Ok((n.clone(), ConstantVal { name: n, level_params: self.name_list(lps, w)?, typ: self.expr(ty, w)? }))
    }

    fn inductive_record(&mut self, body: &Json) -> R<()> {
        let fs = fields("inductive", body, &["types", "ctors", "recs"])?;
        for t in arr_of(fs[0], "inductive.types")? {
            let w = "inductive type";
            let f = fields(
                w,
                t,
                &["name", "levelParams", "type", "numParams", "numIndices", "all", "ctors", "numNested", "isRec", "isReflexive", "isUnsafe"],
            )?;
            let (n, cnst) = self.cval(f[0], f[1], f[2], w)?;
            let v = InductiveVal {
                cnst,
                num_params: nat_of(f[3], w)?,
                num_indices: nat_of(f[4], w)?,
                all: self.name_list(f[5], w)?,
                ctors: self.name_list(f[6], w)?,
                num_nested: nat_of(f[7], w)?,
                is_rec: bool_of(f[8], w)?,
                is_reflexive: bool_of(f[9], w)?,
                is_unsafe: bool_of(f[10], w)?,
            };
            self.declare(n, ConstantInfo::InductInfo(v))?;
        }
        for c in arr_of(fs[1], "inductive.ctors")? {
            let w = "constructor";
            let f = fields(w, c, &["name", "levelParams", "type", "induct", "cidx", "numParams", "numFields", "isUnsafe"])?;
            let (n, cnst) = self.cval(f[0], f[1], f[2], w)?;
            let v = ConstructorVal {
                cnst,
                induct: self.name(f[3], w)?,
                cidx: nat_of(f[4], w)?,
                num_params: nat_of(f[5], w)?,
                num_fields: nat_of(f[6], w)?,
                is_unsafe: bool_of(f[7], w)?,
            };
            self.declare(n, ConstantInfo::CtorInfo(v))?;
        }
        for r in arr_of(fs[2], "inductive.recs")? {
            let w = "recursor";
            let f = fields(w, r, &["name", "levelParams", "type", "all", "numParams", "numIndices", "numMotives", "numMinors", "rules", "k", "isUnsafe"])?;
            let (n, cnst) = self.cval(f[0], f[1], f[2], w)?;
            let mut rules = Vec::new();
            for rule in arr_of(f[8], "recursor.rules")? {
                let g = fields("recursor rule", rule, &["ctor", "nfields", "rhs"])?;
                rules.push(RecursorRule {
                    ctor: self.name(g[0], "recursor rule")?,
                    n_fields: nat_of(g[1], "recursor rule")?,
                    rhs: self.expr(g[2], "recursor rule")?,
                });
            }
            let v = RecursorVal {
                cnst,
                all: self.name_list(f[3], w)?,
                num_params: nat_of(f[4], w)?,
                num_indices: nat_of(f[5], w)?,
                num_motives: nat_of(f[6], w)?,
                num_minors: nat_of(f[7], w)?,
                rules,
                k: bool_of(f[9], w)?,
                is_unsafe: bool_of(f[10], w)?,
            };
            self.declare(n, ConstantInfo::RecInfo(v))?;
        }
        Ok(())
    }

    fn declaration_record(&mut self, tag: &str, body: &Json) -> R<()> {
        match tag {
            "axiom" => {
                let f = fields(tag, body, &["name", "levelParams", "type", "isUnsafe"])?;
                let (n, cnst) = self.cval(f[0], f[1], f[2], tag)?;
                self.declare(n, ConstantInfo::AxiomInfo(AxiomVal { cnst, is_unsafe: bool_of(f[3], tag)? }))
            }
            "def" => {
                let f = fields(tag, body, &["name", "levelParams", "type", "value", "hints", "safety", "all"])?;
                let (n, cnst) = self.cval(f[0], f[1], f[2], tag)?;
                let v = DefinitionVal {
                    cnst,
                    value: self.expr(f[3], tag)?,
                    hints: hints(f[4])?,
                    safety: safety(f[5])?,
                    all: self.name_list(f[6], tag)?,
                };
                self.declare(n, ConstantInfo::DefnInfo(v))
            }
            "thm" => {
                let f = fields(tag, body, &["name", "levelParams", "type", "value", "all"])?;
                let (n, cnst) = self.cval(f[0], f[1], f[2], tag)?;
                let v = TheoremVal { cnst, value: self.expr(f[3], tag)?, all: self.name_list(f[4], tag)? };
                self.declare(n, ConstantInfo::ThmInfo(v))
            }
            "opaque" => {
                let f = fields(tag, body, &["name", "levelParams", "type", "value", "all", "isUnsafe"])?;
                let (n, cnst) = self.cval(f[0], f[1], f[2], tag)?;
                let v = OpaqueVal {
                    cnst,
                    value: self.expr(f[3], tag)?,
                    all: self.name_list(f[4], tag)?,
                    is_unsafe: bool_of(f[5], tag)?,
                };
                self.declare(n, ConstantInfo::OpaqueInfo(v))
            }
            "quot" => {
                let f = fields(tag, body, &["name", "levelParams", "type", "kind"])?;
                let (n, cnst) = self.cval(f[0], f[1], f[2], tag)?;
                self.declare(n, ConstantInfo::QuotInfo(QuotVal { cnst, kind: quot_kind(f[3])? }))
            }
            "inductive" => self.inductive_record(body),
            "meta" => Err("a meta record must be the first line, and appear once".into()),
            o => Err(format!("unknown record {o}")),
        }
    }

    fn meta_record(&mut self, body: &Json) -> R<()> {
        let f = fields("meta", body, &["exporter", "format", "lean"])?;
        let e = fields("meta.exporter", f[0], &["name", "version"])?;
        let fm = fields("meta.format", f[1], &["version"])?;
        let l = fields("meta.lean", f[2], &["githash", "version"])?;
        let name = str_of(e[0], "meta.exporter.name")?;
        if name != "lean4export" {
            return Err(format!("exporter {name}, expected lean4export"));
        }
        let ver = str_of(fm[0], "meta.format.version")?;
        if ver != "3.1.0" {
            return Err(format!("export format {ver}, expected 3.1.0"));
        }
        self.format_version = ver.to_string();
        self.exporter_version = str_of(e[1], "meta.exporter.version")?.to_string();
        self.lean_githash = str_of(l[0], "meta.lean.githash")?.to_string();
        self.lean_version = str_of(l[1], "meta.lean.version")?.to_string();
        self.meta = true;
        Ok(())
    }

    fn step(&mut self, line: &str) -> R<()> {
        let j = json::parse(line)?;
        let Json::Obj(kvs) = &j else { return Err("a record must be an object".into()) };
        if !self.meta {
            let (tag, body) = sole_field("first record", &j)?;
            if tag != "meta" {
                return Err("the first record must be meta".into());
            }
            return self.meta_record(body);
        }
        let has = |k: &str| kvs.iter().any(|(x, _)| x == k);
        if has("in") {
            self.name_record(&j)
        } else if has("il") {
            self.level_record(&j)
        } else if has("ie") {
            self.expr_record(&j)
        } else {
            let (tag, body) = sole_field("declaration", &j)?;
            self.declaration_record(tag, body)
        }
    }
}

pub fn import_file(path: &std::path::Path) -> R<Imported> {
    let f = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut rd = std::io::BufReader::with_capacity(1 << 20, f);
    let mut st = State {
        meta: false,
        names: vec![Name::anon()],
        levels: vec![Level::zero()],
        exprs: Vec::new(),
        constants: Vec::new(),
        declared: HashSet::new(),
        dropped: 0,
        lean_version: String::new(),
        lean_githash: String::new(),
        exporter_version: String::new(),
        format_version: String::new(),
    };
    let mut line = String::new();
    let mut n: u64 = 0;
    loop {
        line.clear();
        let k = rd.read_line(&mut line).map_err(|e| format!("{}: {e}", path.display()))?;
        if k == 0 {
            break;
        }
        n += 1;
        let t = line.trim_end_matches(['\n', '\r']);
        if t.is_empty() {
            continue;
        }
        st.step(t).map_err(|e| format!("{}:{n}: {e}", path.display()))?;
    }
    if !st.meta {
        return Err(format!("{}: empty export", path.display()));
    }
    Ok(Imported {
        format_version: st.format_version,
        lean_version: st.lean_version,
        lean_githash: st.lean_githash,
        exporter_version: st.exporter_version,
        constants: st.constants,
        dropped_syntax_mdata: st.dropped,
        lines: n,
    })
}

pub fn to_env(im: &Imported) -> Env {
    im.constants.iter().map(|(n, c)| (n.clone(), c.clone())).collect()
}
