//! DAG wire decoding (SLIR-v3 section 5, 2LTT-SILICON-B section 2) and syntactic `canon_hash`.
use crate::blake3;
use crate::iface::MAX_ICTX_LEN;
use crate::lvl::Lvl;
use alloc::vec::Vec;

pub const MAX_SYS_BRANCHES: u32 = 16;

#[derive(Clone, Copy, Default)]
pub struct Node {
    pub op: u8,
    pub p: u32,
    pub q: u32,
    pub ks: u32,
    pub ls: u32,
    pub w: u64,
}

impl Node {
    pub fn new(op: u8, p: u32, q: u32, ks: u32, ls: u32, w: u64) -> Node {
        Node {
            op,
            p,
            q,
            ks,
            ls,
            w,
        }
    }
}

#[derive(Default)]
pub struct Frame {
    pub nodes: Vec<Node>,
    pub kids: Vec<u32>,
    pub lvls: Vec<Lvl>,
    pub mfv: Vec<u32>,
    pub mfiv: Vec<u32>,
    pub reach0: Vec<bool>,
    pub tr: u32,
    pub br: u32,
}

impl Frame {
    pub fn kid(&self, n: &Node, j: usize) -> u32 {
        self.kids[n.ks as usize + j]
    }
    pub fn mfv_of(&self, raw: u32) -> u32 {
        match raw & 3 {
            0 => self.mfv[(raw >> 2) as usize],
            3 if raw >> 2 >= 256 => (raw >> 2) - 255,
            _ => 0,
        }
    }
    pub fn mfiv_of(&self, raw: u32) -> u32 {
        match raw & 3 {
            0 => self.mfiv[(raw >> 2) as usize],
            _ => 0,
        }
    }
}

pub fn base_arity(op: u8) -> Option<usize> {
    Some(match op {
        0x01..=0x03 | 0x11 | 0x13..=0x17 | 0x19 | 0x1A | 0x30..=0x34 => 0,
        0x09..=0x0B | 0x0D | 0x1B | 0x36..=0x39 | 0x42 | 0x4D | 0x50 | 0x56 => 1,
        0x5D | 0x65 | 0x68 => 1,
        0x04..=0x07 | 0x0C | 0x12 | 0x29 | 0x2C | 0x3E..=0x41 => 2,
        0x43..=0x47 | 0x49..=0x4B | 0x4E | 0x5E | 0x67 | 0x6D..=0x70 => 2,
        0x08 | 0x22 | 0x28 | 0x2B | 0x3A..=0x3D | 0x48 | 0x4F | 0x51 => 3,
        0x57 | 0x58 | 0x5B | 0x5F..=0x64 | 0x66 | 0x69..=0x6C => 3,
        0x18 | 0x1C | 0x21 | 0x4C | 0x52 | 0x59 | 0x5C => 4,
        0x2E | 0x53..=0x55 | 0x5A => 5,
        0x2A | 0x2D => 6,
        0x20 => 8,
        0x35 => 19,
        // Module B (`0x80..=0xAD`, excluding `0x97`, `0x9D..=0x9F`)
        0x80..=0x82 | 0x86 | 0x87 => 0,
        0x85 | 0x88 | 0x89 | 0x94 | 0x96 | 0xA5 | 0xAA | 0xAB => 1,
        0x83 | 0x84 | 0x8A | 0x8B | 0x8E | 0x8F | 0x99 | 0x9A | 0xA0 | 0xA1 | 0xA6 => 2,
        0x8C => 1, // base A + 2 * branch_cnt
        0x8D | 0x90 | 0x9B => 3,
        0x91 | 0x92 | 0xA7 | 0xA8 => 4,
        0x95 | 0x98 | 0x9C | 0xA2 | 0xA4 | 0xA9 | 0xAC => 5,
        0x93 => 6,
        0xA3 | 0xAD => 7,
        _ => return None,
    })
}

pub fn node_arity(n: &Node) -> usize {
    if n.op == 0x8C {
        1 + 2 * n.p as usize
    } else {
        base_arity(n.op).unwrap_or(0)
    }
}

pub fn binds_ivar(op: u8, j: usize) -> bool {
    matches!((op, j), (0x8D, 0) | (0x8E, 0 | 1) | (0x90, 0) | (0x91, 2))
}

struct Rd<'a>(&'a [u8], usize);

impl Rd<'_> {
    fn u8(&mut self) -> Result<u8, u16> {
        let v = *self.0.get(self.1).ok_or(501u16)?;
        self.1 += 1;
        Ok(v)
    }
    fn uleb(&mut self) -> Result<u32, u16> {
        let mut v = 0u32;
        for n in 0..5 {
            let b = self.u8()?;
            ret_if!(n == 4 && (b & 0x80 != 0 || b > 0x0F), Err(504));
            v |= ((b & 0x7F) as u32) << (7 * n);
            if b & 0x80 == 0 {
                return if n > 0 && b == 0 { Err(503) } else { Ok(v) };
            }
        }
        Err(504)
    }
    fn level(&mut self, ua: u16) -> Result<Lvl, u16> {
        let (c, k) = (self.uleb()?, self.uleb()?);
        ret_if!(c >= 65535 || k > ua as u32 || k > 64, Err(510));
        let mut t: Vec<(u16, u32)> = Vec::new();
        for _ in 0..k {
            let p = self.uleb()?;
            ret_if!(p >= ua as u32, Err(510));
            ret_if!(t.last().is_some_and(|l| p as u16 <= l.0), Err(511));
            let o = self.uleb()?;
            ret_if!(o >= 65535, Err(510));
            t.push((p as u16, o));
        }
        ret_if!(
            t.iter()
                .map(|x| x.1)
                .max()
                .is_some_and(|m| c != 0 && c <= m),
            Err(511)
        );
        Ok(Lvl { c, t })
    }
}

pub struct Ctx<'a>(pub &'a [u16], pub u32, pub u64, pub u16, pub u64);

fn node(rd: &mut Rd, cx: &Ctx, i: u32, fr: &mut Frame) -> Result<(), u16> {
    let op = rd.u8()?;
    let mut ar = base_arity(op).ok_or(505u16)?;
    ret_if!(op >= 0x80 && (cx.4 & 1) == 0, Err(516));
    let (mut p, mut q, mut w) = (0u32, 0u32, 0u64);
    let (ks, ls) = (fr.kids.len() as u32, fr.lvls.len() as u32);
    match op {
        0x01 => {
            p = rd.uleb()?;
            ret_if!(p >= 65536, Err(509));
        }
        0x02 => {
            (p, q) = (rd.uleb()?, rd.uleb()?);
            ret_if!(p >= cx.1 || cx.0[p as usize] as u32 != q, Err(507));
            for _ in 0..q {
                fr.lvls.push(rd.level(cx.3)?);
            }
        }
        0x03 | 0x20 => {
            p = rd.u8()? as u32;
            ret_if!(p >= 2, Err(505));
            if op == 3 {
                fr.lvls.push(rd.level(cx.3)?);
            }
        }
        0x0B | 0x0C => {
            fr.lvls.push(rd.level(cx.3)?);
            fr.lvls.push(rd.level(cx.3)?);
        }
        0x31 => {
            for k in 0..8 {
                w |= (rd.u8()? as u64) << (8 * k);
            }
        }
        0x33 => {
            (p, q) = (rd.uleb()?, rd.uleb()?);
            ret_if!(q > 1 << 21 || p as u64 + q as u64 > cx.2, Err(512));
        }
        0x38 => {
            p = rd.u8()? as u32;
            ret_if!(p >= 16, Err(505));
        }
        0x82 => {
            p = rd.uleb()?;
            ret_if!(p >= MAX_ICTX_LEN, Err(517));
        }
        0x8C => {
            p = rd.u8()? as u32;
            ret_if!(p > MAX_SYS_BRANCHES, Err(505));
            ar = 1 + 2 * p as usize;
        }
        _ => {}
    }
    let mut mf = if op == 1 { p + 1 } else { 0 };
    let mut mfi = if op == 0x82 { p + 1 } else { 0 };
    for j in 0..ar {
        let raw = rd.uleb()?;
        let v = raw >> 2;
        match raw & 3 {
            0 if v >= i => return Err(506),
            1 if v >= cx.1 || cx.0[v as usize] != 0 => return Err(507),
            2 => return Err(508),
            3 if !(1..=11).contains(&v) && !(256..=65791).contains(&v) => return Err(509),
            _ => {}
        }
        let m = fr.mfv_of(raw);
        mf = mf.max(if matches!(op, 4 | 5 | 7) && j == 1 {
            m.saturating_sub(1)
        } else {
            m
        });
        let mi = fr.mfiv_of(raw);
        mfi = mfi.max(if binds_ivar(op, j) {
            mi.saturating_sub(1)
        } else {
            mi
        });
        fr.kids.push(raw);
    }
    fr.mfv.push(mf);
    fr.mfiv.push(mfi);
    fr.nodes.push(Node::new(op, p, q, ks, ls, w));
    Ok(())
}

/// Decode a DAG frame of `nc` nodes in `b`; returns `(code, node_idx)` on failure.
pub fn decode(b: &[u8], nc: u32, roots: &[u32], cx: &Ctx) -> Result<Frame, (u16, u32)> {
    let (mut rd, mut fr) = (Rd(b, 0), Frame::default());
    for i in 0..nc {
        node(&mut rd, cx, i, &mut fr).map_err(|c| (c, i))?;
    }
    ret_if!(rd.1 != b.len(), Err((502, nc)));
    if let Some(&r) = roots.iter().find(|&&r| fr.mfv[r as usize] != 0) {
        return Err((513, r));
    }
    if let Some(&r) = roots.iter().find(|&&r| fr.mfiv[r as usize] != 0) {
        return Err((517, r));
    }
    let mut live = alloc::vec![false; nc as usize];
    let mut reach0 = alloc::vec![false; nc as usize];
    roots.iter().for_each(|&r| {
        live[r as usize] = true;
        reach0[r as usize] = true;
    });
    for i in (0..nc as usize).rev() {
        if live[i] {
            let n = fr.nodes[i];
            let r0 = reach0[i];
            for j in 0..node_arity(&n) {
                let r = fr.kids[n.ks as usize + j];
                if r & 3 == 0 {
                    let idx = (r >> 2) as usize;
                    live[idx] = true;
                    if r0 && !binds_ivar(n.op, j) {
                        reach0[idx] = true;
                    }
                }
            }
        }
    }
    fr.reach0 = reach0;
    live.iter()
        .position(|x| !x)
        .map_or(Ok(fr), |i| Err((514, i as u32)))
}

fn enc_level(o: &mut Vec<u8>, l: &Lvl) {
    o.extend_from_slice(&l.c.to_le_bytes());
    o.extend_from_slice(&(l.t.len() as u16).to_le_bytes());
    l.t.iter().for_each(|&(p, off)| {
        o.extend_from_slice(&p.to_le_bytes());
        o.extend_from_slice(&off.to_le_bytes());
    });
}

pub fn prim_op(v: u32) -> u8 {
    [
        0, 0x11, 0x13, 0x14, 0x15, 0x16, 0x17, 0x19, 0x1A, 0x30, 0x32, 0x34,
    ][v as usize]
}

/// Syntactic bottom-up `canon_hash` of every node of `fr`.
pub fn canon(fr: &Frame, cids: &[[u8; 32]], words: &[u64]) -> Vec<[u8; 32]> {
    let key = blake3::derive("SLIR3:NODE", b"");
    let mut hs: Vec<[u8; 32]> = Vec::with_capacity(fr.nodes.len());
    for n in &fr.nodes {
        let mut pl = alloc::vec![n.op];
        let ls = n.ls as usize;
        match n.op {
            0x01 | 0x82 => pl.extend_from_slice(&n.p.to_le_bytes()),
            0x02 => {
                pl.extend_from_slice(&cids[n.p as usize]);
                pl.extend_from_slice(&(n.q as u16).to_le_bytes());
            }
            0x03 | 0x20 | 0x38 | 0x8C => pl.push(n.p as u8),
            0x31 => pl.extend_from_slice(&n.w.to_le_bytes()),
            0x33 => {
                pl.extend_from_slice(&n.q.to_le_bytes());
                (0..n.q as usize)
                    .for_each(|k| pl.extend_from_slice(&words[n.p as usize + k].to_le_bytes()));
            }
            _ => {}
        }
        let nl = match n.op {
            2 => n.q as usize,
            3 => 1,
            0xB | 0xC => 2,
            _ => 0,
        };
        fr.lvls[ls..ls + nl]
            .iter()
            .for_each(|l| enc_level(&mut pl, l));
        for j in 0..node_arity(n) {
            let raw = fr.kids[n.ks as usize + j];
            let v = raw >> 2;
            let h = match raw & 3 {
                0 => hs[v as usize],
                1 => blake3::keyed_parts(&key, &[&[2], &cids[v as usize], &[0, 0]]),
                _ if v >= 256 => blake3::keyed_parts(&key, &[&[1], &(v - 256).to_le_bytes()]),
                _ => blake3::keyed(&key, &[prim_op(v)]),
            };
            pl.extend_from_slice(&h);
        }
        hs.push(blake3::keyed(&key, &pl));
    }
    hs
}
