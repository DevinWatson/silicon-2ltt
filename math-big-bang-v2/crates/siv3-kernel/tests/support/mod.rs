//! Independent `.slab` Zone-A builder written from SLIR-v3 / 2LTT-SILICON-A only.
#![allow(dead_code)]

use siv3_kernel::blake3;
use siv3_kernel::{Receipt, verify};

pub type KErr = siv3_kernel::Err;

pub const NONCE: [u8; 16] = [
    0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff,
];

// ---- inline primitive TermRefs (`11`-tag) ----
pub const EMPTY: u32 = 7;
pub const UNIT: u32 = 11;
pub const TT: u32 = 15;
pub const BOOL: u32 = 19;
pub const FALSE: u32 = 23;
pub const TRUE: u32 = 27;
pub const NAT: u32 = 31;
pub const ZERO: u32 = 35;
pub const WORD64: u32 = 39;
pub const WSLICE: u32 = 43;
pub const VMSTATE: u32 = 47;
pub fn var(k: u32) -> u32 {
    ((256 + k) << 2) | 3
}
pub fn imp(i: u32) -> u32 {
    (i << 2) | 1
}
pub fn loc(i: u32) -> u32 {
    i << 2
}

// ---- opcodes ----
pub const OP_VAR: u8 = 0x01;
pub const OP_CONST: u8 = 0x02;
pub const OP_SORT: u8 = 0x03;
pub const OP_PI: u8 = 0x04;
pub const OP_LAM: u8 = 0x05;
pub const OP_APP: u8 = 0x06;
pub const OP_SIGMA: u8 = 0x07;
pub const OP_PAIR: u8 = 0x08;
pub const OP_FST: u8 = 0x09;
pub const OP_SND: u8 = 0x0A;
pub const OP_LIFT: u8 = 0x0B;
pub const OP_LIFT_INTRO: u8 = 0x0C;
pub const OP_LOWER: u8 = 0x0D;
pub const OP_EMPTY: u8 = 0x11;
pub const OP_EMPTY_REC: u8 = 0x12;
pub const OP_UNIT: u8 = 0x13;
pub const OP_TT: u8 = 0x14;
pub const OP_BOOL: u8 = 0x15;
pub const OP_FALSE: u8 = 0x16;
pub const OP_TRUE: u8 = 0x17;
pub const OP_BOOL_REC: u8 = 0x18;
pub const OP_NAT: u8 = 0x19;
pub const OP_ZERO: u8 = 0x1A;
pub const OP_SUCC: u8 = 0x1B;
pub const OP_NAT_REC: u8 = 0x1C;
pub const OP_IW: u8 = 0x20;
pub const OP_SUP: u8 = 0x21;
pub const OP_IW_REC: u8 = 0x22;
pub const OP_IDF: u8 = 0x28;
pub const OP_REFL_F: u8 = 0x29;
pub const OP_J_F: u8 = 0x2A;
pub const OP_EQS: u8 = 0x2B;
pub const OP_REFL_S: u8 = 0x2C;
pub const OP_J_S: u8 = 0x2D;
pub const OP_K_S: u8 = 0x2E;
pub const OP_WORD64: u8 = 0x30;
pub const OP_W64_LIT: u8 = 0x31;
pub const OP_WSLICE: u8 = 0x32;
pub const OP_SLICE_LIT: u8 = 0x33;
pub const OP_VM_STATE: u8 = 0x34;
pub const OP_MK_VM_STATE: u8 = 0x35;
pub const OP_VM_REG: u8 = 0x38;
pub const OP_VM_PC: u8 = 0x36;
pub const OP_VM_STATUS: u8 = 0x37;
pub const OP_VM_MEM: u8 = 0x39;
pub const OP_ADD_LO: u8 = 0x3A;
pub const OP_ADD_COUT: u8 = 0x3B;
pub const OP_SUB_LO: u8 = 0x3C;
pub const OP_SUB_BOUT: u8 = 0x3D;
pub const OP_MUL_LO: u8 = 0x3E;
pub const OP_MUL_HI: u8 = 0x3F;
pub const OP_CLMUL_LO: u8 = 0x40;
pub const OP_CLMUL_HI: u8 = 0x41;
pub const OP_CLZ: u8 = 0x42;
pub const OP_SHL: u8 = 0x43;
pub const OP_SHR: u8 = 0x44;
pub const OP_AND: u8 = 0x45;
pub const OP_OR: u8 = 0x46;
pub const OP_XOR: u8 = 0x47;
pub const OP_CMOV: u8 = 0x48;
pub const OP_W64_EQ: u8 = 0x49;
pub const OP_W64_LT: u8 = 0x4A;
pub const OP_W64_BIT: u8 = 0x4B;
pub const OP_W64_BIN_REC: u8 = 0x4C;
pub const OP_SLICE_LEN: u8 = 0x4D;
pub const OP_SLICE_GET: u8 = 0x4E;
pub const OP_SLICE_SET: u8 = 0x4F;
pub const OP_SLICE_ZERO: u8 = 0x50;
pub const OP_SILVM_STEP: u8 = 0x51;
pub const OP_SILVM_EXEC: u8 = 0x52;
pub const OP_AX_BIN_REC_F: u8 = 0x53;
pub const OP_AX_BIN_REC_S: u8 = 0x54;
pub const OP_AX_SILVM_EXEC_STEP: u8 = 0x55;
pub const OP_AX_VM_STATE_ETA: u8 = 0x56;
pub const OP_AX_W64_EXT: u8 = 0x57;
pub const OP_AX_SLICE_LEN_SET: u8 = 0x58;
pub const OP_AX_SLICE_GET_SET_EQ: u8 = 0x59;
pub const OP_AX_SLICE_GET_SET_NE: u8 = 0x5A;
pub const OP_AX_SLICE_GET_OOB: u8 = 0x5B;
pub const OP_AX_SLICE_SET_OOB: u8 = 0x5C;
pub const OP_AX_SLICE_LEN_ZERO: u8 = 0x5D;
pub const OP_AX_SLICE_GET_ZERO: u8 = 0x5E;
pub const OP_AX_W64_AND_BIT: u8 = 0x5F;
pub const OP_AX_W64_OR_BIT: u8 = 0x60;
pub const OP_AX_W64_XOR_BIT: u8 = 0x61;
pub const OP_AX_W64_SHL_BIT: u8 = 0x62;
pub const OP_AX_W64_SHR_BIT: u8 = 0x63;
pub const OP_AX_W64_CMOV_SPEC: u8 = 0x64;
pub const OP_AX_W64_EQ_REFL: u8 = 0x65;
pub const OP_AX_W64_EQ_SOUND: u8 = 0x66;
pub const OP_AX_W64_LT_SPEC: u8 = 0x67;
pub const OP_AX_W64_CLZ_SPEC: u8 = 0x68;
pub const OP_AX_W64_ADD_LO_SPEC: u8 = 0x69;
pub const OP_AX_W64_ADD_COUT_SPEC: u8 = 0x6A;
pub const OP_AX_W64_SUB_LO_SPEC: u8 = 0x6B;
pub const OP_AX_W64_SUB_BOUT_SPEC: u8 = 0x6C;
pub const OP_AX_W64_MUL_LO_SPEC: u8 = 0x6D;
pub const OP_AX_W64_MUL_HI_SPEC: u8 = 0x6E;
pub const OP_AX_W64_CLMUL_LO_SPEC: u8 = 0x6F;
pub const OP_AX_W64_CLMUL_HI_SPEC: u8 = 0x70;

// ---- hashing helpers ----
pub fn derive(ctx: &str, data: &[u8]) -> [u8; 32] {
    blake3::derive(ctx, data)
}
pub fn k_node() -> [u8; 32] {
    derive("SLIR3:NODE", b"")
}
pub fn merkle_of(zone_a: &[u8]) -> [u8; 32] {
    derive("SLIR3:SLAB", zone_a)
}
pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
pub fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

pub fn uleb(mut v: u32) -> Vec<u8> {
    let mut o = vec![];
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            o.push(b);
            return o;
        }
        o.push(b | 0x80);
    }
}

// ---- universe levels ----
#[derive(Clone, Debug)]
pub struct L {
    pub c: u32,
    pub t: Vec<(u32, u32)>,
}
pub fn lc(c: u32) -> L {
    L { c, t: vec![] }
}
pub fn lp(p: u32, o: u32) -> L {
    L {
        c: 0,
        t: vec![(p, o)],
    }
}
impl L {
    pub fn wire(&self) -> Vec<u8> {
        let mut o = uleb(self.c);
        o.extend(uleb(self.t.len() as u32));
        for &(p, off) in &self.t {
            o.extend(uleb(p));
            o.extend(uleb(off));
        }
        o
    }
    pub fn hash(&self) -> Vec<u8> {
        let mut o = self.c.to_le_bytes().to_vec();
        o.extend((self.t.len() as u16).to_le_bytes());
        for &(p, off) in &self.t {
            o.extend((p as u16).to_le_bytes());
            o.extend(off.to_le_bytes());
        }
        o
    }
}

// ---- DAG builder ----
#[derive(Clone, Debug)]
pub struct ImpMeta {
    pub cid: [u8; 32],
    pub kind: u8,
    pub max_rank: u32,
    pub ua: u16,
}

#[derive(Clone)]
pub struct Dag {
    pub frame: Vec<u8>,
    pub hashes: Vec<[u8; 32]>,
    pub imps: Vec<ImpMeta>,
    pub refs: Vec<usize>,
}

fn nhash(tag: u8, pay: &[u8], kids: &[[u8; 32]]) -> [u8; 32] {
    let mut m = vec![tag];
    m.extend_from_slice(pay);
    for k in kids {
        m.extend_from_slice(k);
    }
    blake3::keyed(&k_node(), &m)
}

impl Dag {
    pub fn new(imps: &[ImpMeta]) -> Dag {
        Dag {
            frame: vec![],
            hashes: vec![],
            imps: imps.to_vec(),
            refs: vec![],
        }
    }
    pub fn len(&self) -> u32 {
        self.hashes.len() as u32
    }
    fn href(&mut self, raw: u32) -> [u8; 32] {
        let v = raw >> 2;
        match raw & 3 {
            0 => self.hashes[v as usize],
            1 => {
                self.refs.push(v as usize);
                let mut p = self.imps[v as usize].cid.to_vec();
                p.extend(0u16.to_le_bytes());
                nhash(2, &p, &[])
            }
            3 if v >= 256 => nhash(1, &(v - 256).to_le_bytes(), &[]),
            3 => {
                let tag = match v {
                    1 => 0x11,
                    2 => 0x13,
                    3 => 0x14,
                    4 => 0x15,
                    5 => 0x16,
                    6 => 0x17,
                    7 => 0x19,
                    8 => 0x1A,
                    9 => 0x30,
                    10 => 0x32,
                    11 => 0x34,
                    _ => panic!("bad inline"),
                };
                nhash(tag, &[], &[])
            }
            _ => panic!("cut ref"),
        }
    }
    /// General node: wire payload, hash payload, children. Returns local raw ref.
    pub fn node(&mut self, op: u8, wire: &[u8], hpay: &[u8], kids: &[u32]) -> u32 {
        let hs: Vec<[u8; 32]> = kids.iter().map(|&k| self.href(k)).collect();
        self.frame.push(op);
        self.frame.extend_from_slice(wire);
        for &k in kids {
            self.frame.extend(uleb(k));
        }
        self.hashes.push(nhash(op, hpay, &hs));
        loc(self.len() - 1)
    }
    /// Node with empty payload.
    pub fn n(&mut self, op: u8, kids: &[u32]) -> u32 {
        self.node(op, &[], &[], kids)
    }
    /// Push hand-crafted (possibly malformed) bytes as one node with a dummy hash.
    pub fn raw(&mut self, bytes: &[u8]) -> u32 {
        self.frame.extend_from_slice(bytes);
        self.hashes.push([0xEE; 32]);
        loc(self.len() - 1)
    }
    pub fn var(&mut self, k: u32) -> u32 {
        self.node(OP_VAR, &uleb(k), &k.to_le_bytes(), &[])
    }
    pub fn sort(&mut self, s: u8, l: &L) -> u32 {
        let mut w = vec![s];
        w.extend(l.wire());
        let mut h = vec![s];
        h.extend(l.hash());
        self.node(OP_SORT, &w, &h, &[])
    }
    pub fn konst(&mut self, i: u32, ls: &[L]) -> u32 {
        let mut w = uleb(i);
        w.extend(uleb(ls.len() as u32));
        for l in ls {
            w.extend(l.wire());
        }
        self.refs.push(i as usize);
        let mut h = self.imps[i as usize].cid.to_vec();
        h.extend((ls.len() as u16).to_le_bytes());
        for l in ls {
            h.extend(l.hash());
        }
        self.node(OP_CONST, &w, &h, &[])
    }
    pub fn lift(&mut self, u: &L, v: &L, a: u32) -> u32 {
        let mut w = u.wire();
        w.extend(v.wire());
        let mut h = u.hash();
        h.extend(v.hash());
        self.node(OP_LIFT, &w, &h, &[a])
    }
    pub fn lift_intro(&mut self, u: &L, v: &L, a: u32, x: u32) -> u32 {
        let mut w = u.wire();
        w.extend(v.wire());
        let mut h = u.hash();
        h.extend(v.hash());
        self.node(OP_LIFT_INTRO, &w, &h, &[a, x])
    }
    pub fn w64(&mut self, v: u64) -> u32 {
        self.node(OP_W64_LIT, &v.to_le_bytes(), &v.to_le_bytes(), &[])
    }
    pub fn slice_lit(&mut self, off: u32, len: u32, words: &[u64]) -> u32 {
        let mut w = uleb(off);
        w.extend(uleb(len));
        let mut h = len.to_le_bytes().to_vec();
        for x in words {
            h.extend(x.to_le_bytes());
        }
        self.node(OP_SLICE_LIT, &w, &h, &[])
    }
    pub fn vm_reg(&mut self, r: u8, s: u32) -> u32 {
        self.node(OP_VM_REG, &[r], &[r], &[s])
    }
    pub fn iw(&mut self, stage: u8, kids: &[u32]) -> u32 {
        self.node(OP_IW, &[stage], &[stage], kids)
    }
    pub fn pi(&mut self, a: u32, b: u32) -> u32 {
        self.n(OP_PI, &[a, b])
    }
    pub fn lam(&mut self, a: u32, b: u32) -> u32 {
        self.n(OP_LAM, &[a, b])
    }
    pub fn lams(&mut self, doms: &[u32], mut body: u32) -> u32 {
        for &a in doms.iter().rev() {
            body = self.lam(a, body);
        }
        body
    }
    pub fn app(&mut self, f: u32, a: u32) -> u32 {
        self.n(OP_APP, &[f, a])
    }
    pub fn leaf(&mut self, op: u8) -> u32 {
        self.n(op, &[])
    }
    fn root(r: u32) -> u32 {
        assert_eq!(r & 3, 0, "root must be a local node");
        r >> 2
    }
    fn lower_bound(&self) -> u32 {
        let mut lb = 0u32;
        let mut seen = self.refs.clone();
        seen.sort();
        seen.dedup();
        for r in seen {
            let m = &self.imps[r];
            let v = if m.kind == 0 {
                m.max_rank.saturating_add(1)
            } else {
                m.max_rank
            };
            lb = lb.max(v);
        }
        lb
    }
    pub fn item(self, kind: u8, ua: u16, ty: u32, body: u32) -> Item {
        let (t, b) = (Self::root(ty), Self::root(body));
        let cid = cid_of(
            kind,
            0,
            0,
            ua,
            &self.hashes[t as usize],
            &self.hashes[b as usize],
        );
        Item {
            kind,
            ua,
            caps: 0,
            ax: 0,
            node_count: self.len(),
            type_root: t,
            body_root: b,
            cid,
            rank: self.lower_bound(),
            kind_flags: kind as u32,
            pad0: 0,
            reserved: [0; 20],
            frame: self.frame,
        }
    }
    pub fn thm(self, ua: u16, ty: u32, body: u32) -> Item {
        self.item(0, ua, ty, body)
    }
    pub fn into_imp(self, kind: u8, ua: u16, ty: u32, body: Option<u32>) -> Imp {
        let t = Self::root(ty);
        let b = body.map(Self::root);
        let bh = b.map(|b| self.hashes[b as usize]);
        let cid = match bh {
            Some(h) => cid_of(1, 0, 0, ua, &self.hashes[t as usize], &h),
            None => cid_of(0, 0, 0, ua, &self.hashes[t as usize], &[0; 32]),
        };
        let mut ast = self.len().to_le_bytes().to_vec();
        ast.extend(t.to_le_bytes());
        if let Some(b) = b {
            ast.extend(b.to_le_bytes());
        }
        ast.extend_from_slice(&self.frame);
        Imp {
            cid,
            caps: 0,
            ax: 0,
            max_rank: self.lower_bound(),
            ua,
            kind_flags: kind as u16,
            ast,
            kind,
            node_count: self.len(),
        }
    }
    /// `THM` import of a closed type `ty`.
    pub fn thm_imp(self, ua: u16, ty: u32) -> Imp {
        self.into_imp(0, ua, ty, None)
    }
    pub fn def_imp(self, ua: u16, ty: u32, body: u32) -> Imp {
        self.into_imp(1, ua, ty, Some(body))
    }
}

pub fn cid_of(kind: u8, caps: u64, ax: u64, ua: u16, th: &[u8; 32], bh: &[u8; 32]) -> [u8; 32] {
    let mut p = caps.to_le_bytes().to_vec();
    p.extend(ax.to_le_bytes());
    p.extend(ua.to_le_bytes());
    p.extend_from_slice(th);
    if kind == 1 {
        p.extend_from_slice(bh);
        derive("SLIR3:DEF", &p)
    } else {
        derive("SLIR3:THM", &p)
    }
}

#[derive(Clone, Debug)]
pub struct Imp {
    pub cid: [u8; 32],
    pub caps: u64,
    pub ax: u64,
    pub max_rank: u32,
    pub ua: u16,
    pub kind_flags: u16,
    pub ast: Vec<u8>,
    pub kind: u8,
    pub node_count: u32,
}
impl Imp {
    pub fn meta(&self) -> ImpMeta {
        ImpMeta {
            cid: self.cid,
            kind: self.kind,
            max_rank: self.max_rank,
            ua: self.ua,
        }
    }
}
pub fn metas(v: &[Imp]) -> Vec<ImpMeta> {
    v.iter().map(|i| i.meta()).collect()
}

#[derive(Clone, Debug)]
pub struct Item {
    pub kind: u8,
    pub ua: u16,
    pub caps: u64,
    pub ax: u64,
    pub node_count: u32,
    pub type_root: u32,
    pub body_root: u32,
    pub cid: [u8; 32],
    pub rank: u32,
    pub kind_flags: u32,
    pub pad0: u16,
    pub reserved: [u8; 20],
    pub frame: Vec<u8>,
}

// ---- slab assembly ----
#[derive(Clone, Debug)]
pub struct Slab {
    pub proto: u32,
    pub flags: u32,
    pub caps: u64,
    pub pad: [u8; 30],
    pub imports: Vec<Imp>,
    pub items: Vec<Item>,
    pub words: Vec<u64>,
    pub force_words: bool,
    /// extra / overriding TLVs: (tag, flags, payload); replaces a generated TLV of the same tag.
    pub extra: Vec<(u16, u16, Vec<u8>)>,
    pub drop_tags: Vec<u16>,
    pub zone_b: Vec<u8>,
}

#[derive(Clone, Debug, Default)]
pub struct Layout {
    pub tlv: Vec<(u16, u32, u32)>,
    pub zone_a_len: u32,
}
impl Layout {
    pub fn off(&self, tag: u16) -> usize {
        self.tlv.iter().find(|t| t.0 == tag).unwrap().1 as usize
    }
    pub fn len(&self, tag: u16) -> usize {
        self.tlv.iter().find(|t| t.0 == tag).unwrap().2 as usize
    }
    pub fn dir(&self, i: usize) -> usize {
        64 + 16 * i
    }
    pub fn item_entry(&self, k: usize) -> usize {
        self.off(6) + 64 * k
    }
    pub fn imp_entry(&self, i: usize) -> usize {
        self.off(1) + 8 + 64 * i
    }
    pub fn idx(&self, tag: u16) -> usize {
        self.tlv.iter().position(|t| t.0 == tag).unwrap()
    }
}

pub fn align64(x: usize) -> usize {
    (x + 63) & !63
}

impl Slab {
    pub fn new(items: Vec<Item>) -> Slab {
        Slab {
            proto: 0x301,
            flags: 0,
            caps: 0,
            pad: [0; 30],
            imports: vec![],
            items,
            words: vec![],
            force_words: false,
            extra: vec![],
            drop_tags: vec![],
            zone_b: vec![],
        }
    }
    pub fn with_imports(imports: Vec<Imp>, items: Vec<Item>) -> Slab {
        let mut s = Slab::new(items);
        s.imports = imports;
        s
    }
    pub fn build(&self) -> (Vec<u8>, Layout) {
        let mut tl: Vec<(u16, u16, Vec<u8>)> = vec![];
        if !self.imports.is_empty() {
            let mut t = (self.imports.len() as u32).to_le_bytes().to_vec();
            t.extend(0u32.to_le_bytes());
            let mut arena = vec![];
            for i in &self.imports {
                t.extend_from_slice(&i.cid);
                t.extend(i.caps.to_le_bytes());
                t.extend(i.ax.to_le_bytes());
                t.extend(i.max_rank.to_le_bytes());
                t.extend(i.ua.to_le_bytes());
                t.extend(i.kind_flags.to_le_bytes());
                t.extend((arena.len() as u32).to_le_bytes());
                t.extend((i.ast.len() as u32).to_le_bytes());
                arena.extend_from_slice(&i.ast);
            }
            tl.push((1, 1, t));
            tl.push((4, 1, arena));
        }
        if !self.words.is_empty() || self.force_words {
            tl.push((
                5,
                1,
                self.words.iter().flat_map(|w| w.to_le_bytes()).collect(),
            ));
        }
        let (mut mt, mut arena) = (vec![], vec![]);
        for m in &self.items {
            mt.extend(m.kind_flags.to_le_bytes());
            mt.extend(m.ua.to_le_bytes());
            mt.extend(m.pad0.to_le_bytes());
            mt.extend(m.caps.to_le_bytes());
            mt.extend(m.ax.to_le_bytes());
            mt.extend((arena.len() as u32).to_le_bytes());
            mt.extend((m.frame.len() as u32).to_le_bytes());
            mt.extend(m.node_count.to_le_bytes());
            mt.extend(m.type_root.to_le_bytes());
            mt.extend(m.body_root.to_le_bytes());
            mt.extend_from_slice(&m.reserved);
            arena.extend_from_slice(&m.frame);
        }
        tl.push((6, 1, mt));
        tl.push((7, 1, arena));
        for e in &self.extra {
            tl.retain(|t| t.0 != e.0);
            tl.push(e.clone());
        }
        tl.retain(|t| !self.drop_tags.contains(&t.0));
        tl.sort_by_key(|t| t.0);
        assemble(self, &tl)
    }
    pub fn bytes(&self) -> Vec<u8> {
        self.build().0
    }
    pub fn infos(&self, vm: &[u64]) -> Vec<MInfo> {
        self.items
            .iter()
            .enumerate()
            .map(|(k, m)| MInfo {
                kind: m.kind,
                cid: m.cid,
                rank: m.rank,
                caps: m.caps,
                ax: m.ax,
                node_count: m.node_count,
                vm: vm.get(k).copied().unwrap_or(0),
            })
            .collect()
    }
}

/// Lay out header + directory + 64-aligned payloads (+ zone B).
pub fn assemble(s: &Slab, tl: &[(u16, u16, Vec<u8>)]) -> (Vec<u8>, Layout) {
    let n = tl.len();
    let mut pos = align64(64 + 16 * n);
    let mut offs = vec![];
    for t in tl {
        offs.push(pos);
        pos = align64(pos + t.2.len());
    }
    let end = tl
        .iter()
        .zip(&offs)
        .map(|(t, o)| o + t.2.len())
        .max()
        .unwrap_or(0)
        .max(64 + 16 * n);
    let zlen = ((end + 4095) & !4095).max(4096);
    let mut b = vec![0u8; zlen];
    b[0..8].copy_from_slice(&[0x53, 0x4C, 0x41, 0x42, 3, 1, 0, 0]);
    b[8..12].copy_from_slice(&s.proto.to_le_bytes());
    b[12..16].copy_from_slice(&s.flags.to_le_bytes());
    b[16..24].copy_from_slice(&s.caps.to_le_bytes());
    b[24..28].copy_from_slice(&(zlen as u32).to_le_bytes());
    b[28..32].copy_from_slice(&(s.items.len() as u32).to_le_bytes());
    b[32..34].copy_from_slice(&(n as u16).to_le_bytes());
    b[34..64].copy_from_slice(&s.pad);
    let mut lay = Layout {
        tlv: vec![],
        zone_a_len: zlen as u32,
    };
    for (i, (t, o)) in tl.iter().zip(&offs).enumerate() {
        let d = 64 + 16 * i;
        b[d..d + 2].copy_from_slice(&t.0.to_le_bytes());
        b[d + 2..d + 4].copy_from_slice(&t.1.to_le_bytes());
        b[d + 4..d + 8].copy_from_slice(&(*o as u32).to_le_bytes());
        b[d + 8..d + 12].copy_from_slice(&(t.2.len() as u32).to_le_bytes());
        b[*o..*o + t.2.len()].copy_from_slice(&t.2);
        lay.tlv.push((t.0, *o as u32, t.2.len() as u32));
    }
    b.extend_from_slice(&s.zone_b);
    (b, lay)
}

// ---- patch helpers ----
pub fn set16(b: &mut [u8], off: usize, v: u16) {
    b[off..off + 2].copy_from_slice(&v.to_le_bytes());
}
pub fn set32(b: &mut [u8], off: usize, v: u32) {
    b[off..off + 4].copy_from_slice(&v.to_le_bytes());
}
pub fn set64(b: &mut [u8], off: usize, v: u64) {
    b[off..off + 8].copy_from_slice(&v.to_le_bytes());
}
pub fn get32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(b[off..off + 4].try_into().unwrap())
}

// ---- reference R_N (SLIR-v3 §10.2) ----
#[derive(Clone, Debug)]
pub struct MInfo {
    pub kind: u8,
    pub cid: [u8; 32],
    pub rank: u32,
    pub caps: u64,
    pub ax: u64,
    pub node_count: u32,
    pub vm: u64,
}
pub fn ref_rn(nonce: &[u8; 16], slab_caps: u64, merkle: &[u8; 32], ms: &[MInfo]) -> [u8; 32] {
    let mut p = nonce.to_vec();
    p.extend(0x301u32.to_le_bytes());
    p.extend(slab_caps.to_le_bytes());
    p.extend_from_slice(merkle);
    assert_eq!(p.len(), 60);
    let mut r = derive("SLIR3:MAC", &p);
    for (k, m) in ms.iter().enumerate() {
        let mut q = r.to_vec();
        q.extend((k as u32).to_le_bytes());
        q.push(m.kind);
        q.extend([0u8; 3]);
        q.extend_from_slice(&m.cid);
        q.extend(m.rank.to_le_bytes());
        q.extend(m.caps.to_le_bytes());
        q.extend(m.ax.to_le_bytes());
        q.extend(m.node_count.to_le_bytes());
        q.extend(m.vm.to_le_bytes());
        assert_eq!(q.len(), 104);
        r = derive("SLIR3:MAC", &q);
    }
    r
}

/// Expected `vm_summary` (2LTT §8.4 R-VM-SUMMARY) for a list of (node_idx, op, final state).
pub fn vm_summary(nodes: &[(u32, u8, u64, u64, [u64; 16], Vec<u64>)]) -> u64 {
    if nodes.is_empty() {
        return 0;
    }
    let mut m = vec![];
    for (idx, op, pc, st, regs, mem) in nodes {
        m.extend(idx.to_le_bytes());
        m.push(*op);
        m.extend(pc.to_le_bytes());
        m.extend(st.to_le_bytes());
        for r in regs {
            m.extend(r.to_le_bytes());
        }
        m.extend((mem.len() as u64).to_le_bytes());
        let mw: Vec<u8> = mem.iter().flat_map(|w| w.to_le_bytes()).collect();
        m.extend(derive("SLIR3:NODE", &mw));
    }
    let d = derive("SLIR3:STEP", &m);
    u64::from_le_bytes(d[0..8].try_into().unwrap())
}

/// SilVM-0 instruction word encoder.
pub fn ins(op: u64, rd1: u64, rd2: u64, rs1: u64, rs2: u64, rs3: u64, imm: u64) -> u64 {
    (op << 58) | (rd1 << 54) | (rd2 << 50) | (rs1 << 46) | (rs2 << 42) | (rs3 << 38) | imm
}

// ---- running the kernel ----
#[cfg(miri)]
pub fn run(bytes: &[u8], nonce: [u8; 16]) -> Result<Receipt, KErr> {
    // Under Miri, spawning a 256 MiB stack thread per test is unnecessary overhead;
    // run directly on the test thread.
    verify(bytes, &nonce)
}

#[cfg(not(miri))]
pub fn run(bytes: &[u8], nonce: [u8; 16]) -> Result<Receipt, KErr> {
    let b = bytes.to_vec();
    let (tx, rx) = std::sync::mpsc::channel();
    let h = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let r = verify(&b[..], &nonce);
            let _ = tx.send(r);
        })
        .unwrap();
    match rx.recv_timeout(std::time::Duration::from_secs(120)) {
        Ok(r) => {
            let _ = h.join();
            r
        }
        Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
            let _ = h.join();
            panic!("kernel panicked")
        }
        Err(_) => panic!("kernel hung (>120s)"),
    }
}

pub fn ok(b: &[u8]) -> Receipt {
    match run(b, NONCE) {
        Ok(r) => r,
        Err(e) => panic!(
            "expected OK, got ERR {} {} {} {}",
            e.phase(),
            e.code,
            e.item,
            e.node
        ),
    }
}
pub fn err(b: &[u8], code: u16, item: u32, node: u32) {
    match run(b, NONCE) {
        Ok(_) => panic!("expected ERR {code} ({item},{node}), got OK"),
        Err(e) => assert_eq!((e.code, e.item, e.node), (code, item, node), "got {e:?}"),
    }
}
/// Check code and item index only (node index is implementation-defined for deep errors).
pub fn errc(b: &[u8], code: u16, item: u32) {
    match run(b, NONCE) {
        Ok(_) => panic!("expected ERR {code} (item {item}), got OK"),
        Err(e) => assert_eq!((e.code, e.item), (code, item), "got {e:?}"),
    }
}

// ---- common building blocks ----
/// Minimal valid THM item: `zero : Nat`.
pub fn nat_zero() -> Item {
    let mut d = Dag::new(&[]);
    let t = d.leaf(OP_NAT);
    let b = d.leaf(OP_ZERO);
    d.thm(0, t, b)
}
/// Valid THM item whose type is `Sort(F,l+1)`... `Sort(s, lvl) : type`, body `Sort(s, lvl-1)`.
pub fn base() -> Slab {
    Slab::new(vec![nat_zero()])
}
/// Item `ty` / `body` built with closure `f`.
pub fn item_with(imps: &[ImpMeta], f: impl FnOnce(&mut Dag) -> (u32, u32)) -> Item {
    let mut d = Dag::new(imps);
    let (t, b) = f(&mut d);
    d.thm(0, t, b)
}
pub fn slab1(f: impl FnOnce(&mut Dag) -> (u32, u32)) -> Slab {
    Slab::new(vec![item_with(&[], f)])
}
