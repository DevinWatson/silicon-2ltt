//! 64-bit ALU, `WordSlice`, and the `SilVM-0` ISA with its step / exec semantics.
use crate::R;
use crate::nbe::*;
use alloc::rc::Rc;
use alloc::vec::Vec;

/// ALU operation `op` (0x3A..=0x4B) on literals; booleans are returned as 0 / 1.
pub fn alu_u(op: u8, x: &[u64]) -> u64 {
    let (a, b, z) = (x[0], *x.get(1).unwrap_or(&0), *x.get(2).unwrap_or(&0));
    let (s, p) = (
        a as u128 + b as u128 + (z & 1) as u128,
        a as u128 * b as u128,
    );
    let cl = (0..64)
        .filter(|i| b >> i & 1 == 1)
        .fold(0u128, |r, i| r ^ (a as u128) << i);
    let sh =
        |f: fn(u64, u32) -> Option<u64>| u32::try_from(b).ok().and_then(|s| f(a, s)).unwrap_or(0);
    match op {
        0x3A => s as u64,
        0x3B => (s >> 64) as u64,
        0x3C => a.wrapping_sub(b).wrapping_sub(z & 1),
        0x3D => ((a as u128) < b as u128 + (z & 1) as u128) as u64,
        0x3E => p as u64,
        0x3F => (p >> 64) as u64,
        0x40 => cl as u64,
        0x41 => (cl >> 64) as u64,
        0x42 => a.leading_zeros() as u64,
        0x43 => sh(u64::checked_shl),
        0x44 => sh(u64::checked_shr),
        0x45 => a & b,
        0x46 => a | b,
        0x47 => a ^ b,
        0x48 => [z, b][(a != 0) as usize],
        0x49 => (a == b) as u64,
        0x4A => (a < b) as u64,
        _ => (b < 64 && a >> b & 1 == 1) as u64,
    }
}

#[rustfmt::skip]
const MASK: [u64; 21] = [
    0x3F_FFFF_FFFF, 0x3F_FFFF_FFFF, 0x3FF_FFFF_FFFF, 0x3FF_FFFF_FFFF, 0x003C_3FFF_FFFF_FFFF, 0x003C_03FF_FFFF_FFFF,
    0x003C_03FF_FFFF_FFFF, 0x003C_03FF_FFFF_FFFF, 0x003C_03FF_FFFF_FFFF, 0x003C_03FF_FFFF_FFFF, 0x003C_003F_FFFF_FFFF,
    0x003C_03FF_FFFF_FFFF, 0x003C_03FF_FFFF_FFFF, 0x003C_3FFF_FFFF_FFFF, 0x003C_3FFF_FFFF_FFFF, 0x03FC_03FF_FFFF_FFFF,
    0x003F_FFFF_FFFF_FFFF, 0x003F_FFFF_FFFF_FFFF, 0x003F_FFC0_0000_0000, 0x03FC_3FC0_0000_0000, 0x03FF_FFFF_FFFF_FFFF,
];

/// Ground `VMState`.
pub struct Gs(pub u64, pub u64, pub [u64; 16], pub Vec<u64>);

/// Decode an instruction word: `None` on `TRAP(2)` (`PC_OOB`, `BAD_OP`, `NONZERO_UNUSED`).
fn decode(prog: &[u64], pc: u64) -> Option<(usize, [usize; 5], u64)> {
    let w = *prog.get(usize::try_from(pc).ok()?)?;
    let (op, f) = ((w >> 58) as usize, |s: u32| ((w >> s) & 15) as usize);
    (op < 21 && w & MASK[op] == 0)
        .then(|| (op, [f(54), f(50), f(46), f(42), f(38)], w & ((1 << 38) - 1)))
}

impl Gs {
    /// One ISA instruction (status must be 0). Returns true on a successful `STORE_MEM`.
    fn exec1(&mut self, prog: &[u64], inp: &[u64]) -> bool {
        bail!(Some((op, f, imm)) = decode(prog, self.0), self.trap());
        let t = [self.2[f[2]], self.2[f[3]], self.2[f[4]]];
        let (a, b, mut npc, mut store) = (t[0], t[1], self.0 + 1, false);
        let s = if matches!(op, 13 | 16) {
            inp
        } else {
            &self.3[..]
        };
        match op {
            0..=3 => {
                self.2[f[0]] = alu_u(0x3A + 2 * op as u8, &t);
                self.2[f[1]] = alu_u(0x3B + 2 * op as u8, &t);
            }
            4..=12 => self.2[f[0]] = alu_u(0x3E + op as u8, &t),
            13 | 14 => {
                bail!(Some(&v) = s.get(a as usize), self.trap());
                self.2[f[0]] = v;
            }
            15 => {
                bail!(Some(m) = self.3.get_mut(a as usize), self.trap());
                (*m, store) = (b, true);
            }
            16 | 17 => self.2[f[0]] = s.len() as u64,
            18 => self.2[f[0]] = imm,
            19 => npc = if a != 0 { imm } else { npc },
            _ => (self.1, npc) = (1, self.0),
        }
        self.0 = npc;
        store
    }
    fn trap(&mut self) -> bool {
        self.1 = 2;
        false
    }
}

impl Chk {
    pub fn alu(&mut self, op: u8, k: &[Val]) -> R<Val> {
        rec_op!(self, {
            let ws: Vec<Val> = k.iter().map(|&a| self.whnf(a)).collect::<R<_>>()?;
            ret_if!((0x4D..=0x50).contains(&op), self.slice(op, &ws));
            let bl = matches!(op, 0x49..=0x4B);
            let mut xs = Vec::new();
            for &w in &ws {
                let Val::W(x) = w else {
                    return self.neu(if bl { BOOL } else { WORD }, op, &ws);
                };
                xs.push(x);
            }
            let r = alu_u(op, &xs);
            Ok(if !bl {
                Val::W(r)
            } else if r == 1 {
                TRUE
            } else {
                FALSE
            })
        })
    }
    fn charge(&mut self, n: u64) -> R<()> {
        let t = (self.slc as u64).saturating_add(n);
        self.slc = t.min(u32::MAX as u64) as u32;
        need!(self, t > 1 << 23, 804);
        Ok(())
    }
    fn slice(&mut self, op: u8, k: &[Val]) -> R<Val> {
        let s = match self.vr(k[0]) {
            Some(V::Sl(s)) => Some(s.clone()),
            _ => None,
        };
        Ok(match (op, s, k) {
            (0x4D, Some(s), _) => Val::W(s.len() as u64),
            (0x4E, Some(s), [_, Val::W(i)]) => Val::W(s.get(*i as usize).copied().unwrap_or(0)),
            (0x4F, Some(s), [_, Val::W(i), Val::W(v)]) => {
                ret_if!(*i >= s.len() as u64, Ok(k[0]));
                self.charge(s.len() as u64)?;
                let mut n = (*s).clone();
                n[*i as usize] = *v;
                self.mk(V::Sl(Rc::new(n)))?
            }
            (0x50, _, [Val::W(n)]) => {
                let m = (*n).min(1 << 21);
                self.charge(m)?;
                self.mk(V::Sl(Rc::new(alloc::vec![0; m as usize])))?
            }
            _ => return self.neu(if op >= 0x4F { SLICE } else { WORD }, op, k),
        })
    }
    pub fn vm_proj(&mut self, op: u8, reg: u32, s: Val) -> R<Val> {
        rec_op!(self, {
            let s = self.whnf(s)?;
            let i = [0, 1, 2 + reg as usize, 18][if op == 0x39 { 3 } else { (op - 0x36) as usize }];
            match self.vr(s) {
                Some(V::Mk(a)) => Ok(a[i]),
                _ => self.neun(
                    if op == 0x39 { SLICE } else { WORD },
                    op,
                    reg,
                    Vec::new(),
                    &[s],
                ),
            }
        })
    }
    pub(crate) fn ground(&mut self, s: Val) -> R<Option<Gs>> {
        bail!(Some(V::Mk(a)) = self.whnf_v(s)?, Ok(None));
        let mut x = [0u64; 18];
        for (j, slot) in x.iter_mut().enumerate() {
            bail!(Val::W(v) = self.whnf(a[j])?, Ok(None));
            *slot = v;
        }
        let m = self.slit(a[18])?;
        Ok(m.map(|m| {
            Gs(
                x[0],
                x[1],
                x[2..].try_into().unwrap_or([0; 16]),
                (*m).clone(),
            )
        }))
    }
    fn gval(&mut self, g: Gs) -> R<Val> {
        let mut v = alloc::vec![Val::W(g.0), Val::W(g.1)];
        v.extend(g.2.iter().map(|&x| Val::W(x)));
        v.push(self.mk(V::Sl(Rc::new(g.3)))?);
        self.mk(V::Mk(Rc::new(v)))
    }
    pub(crate) fn slit(&mut self, x: Val) -> R<Option<Rc<Vec<u64>>>> {
        Ok(match self.whnf_v(x)? {
            Some(V::Sl(s)) => Some(s),
            _ => None,
        })
    }
    fn tr(&mut self, g: &Gs, p: &[u64]) {
        if let Some((_, max)) = self.trace.filter(|&(m, _)| m == self.cur.0) {
            if (self.rows.len() as u64) < max {
                let op = p.get(g.0 as usize).map_or(0xFF, |w| (w >> 58) as u8);
                self.rows.push(crate::TraceRow {
                    node: self.cur.1,
                    pc: g.0,
                    status: g.1,
                    op,
                    regs: g.2,
                });
            }
        }
    }
    fn vm_cost(&mut self) -> R<()> {
        self.vm += 1;
        need!(self, self.vm > 1 << 30, 805);
        Ok(())
    }
    fn idle(&mut self, st: Val) -> R<bool> {
        let s = self.vm_proj(0x37, 0, st)?;
        Ok(matches!(self.whnf(s)?, Val::W(c) if c != 0))
    }
    fn fast(
        &mut self,
        p: Option<&Rc<Vec<u64>>>,
        i: Option<&Rc<Vec<u64>>>,
        st: Val,
        n: u64,
    ) -> R<Option<Val>> {
        let (Some(p), Some(i), 0) = (p, i, self.ictx) else {
            return Ok(None);
        };
        let Some(mut g) = self.ground(st)?.filter(|g| g.1 == 0) else {
            return Ok(None);
        };
        let (mut k, mut stored) = (0, false);
        while k < n && g.1 == 0 {
            (k += 1, self.vm_cost()?, self.tr(&g, p));
            stored |= g.exec1(p, i);
        }
        if stored {
            self.charge(g.3.len() as u64)?;
        }
        Ok(Some(self.gval(g)?))
    }
    pub fn silvm_step(&mut self, prog: Val, inp: Val, st: Val) -> R<Val> {
        rec_op!(self, {
            ret_if!(self.idle(st)?, Ok(st));
            let (p, i) = (self.slit(prog)?, self.slit(inp)?);
            if let Some(v) = self.fast(p.as_ref(), i.as_ref(), st, 1)? {
                return Ok(v);
            }
            let (pc, sv) = (self.vm_proj(0x36, 0, st)?, self.vm_proj(0x37, 0, st)?);
            if let (Some(p), Val::W(pc), Val::W(0)) = (p, self.whnf(pc)?, self.whnf(sv)?) {
                return self.sym(&p, inp, st, pc);
            }
            self.neu(VMS, 0x51, &[prog, inp, st])
        })
    }
    pub fn silvm_exec(&mut self, prog: Val, inp: Val, st: Val, gas: Val) -> R<Val> {
        rec_op!(self, {
            let g = self.whnf(gas)?;
            ret_if!(g == Val::W(0) || self.idle(st)?, Ok(st));
            bail!(Val::W(n) = g, self.neu(VMS, 0x52, &[prog, inp, st, g]));
            let (p, i) = (self.slit(prog)?, self.slit(inp)?);
            if let Some(v) = self.fast(p.as_ref(), i.as_ref(), st, n)? {
                return Ok(v);
            }
            let s1 = self.silvm_exec(prog, inp, st, Val::W(n >> 1))?;
            let s2 = self.silvm_exec(prog, inp, s1, Val::W(n >> 1))?;
            if n & 1 == 1 {
                self.silvm_step(prog, inp, s2)
            } else {
                Ok(s2)
            }
        })
    }
    fn b2w(&mut self, b: Val) -> R<Val> {
        match self.whnf(b)? {
            TRUE => Ok(Val::W(1)),
            FALSE => Ok(Val::W(0)),
            b => {
                let p = self.tm("[] (lam (_ Bool) Word64)", &[], &[])?;
                self.prim(0x18, 0, &[p, Val::W(0), Val::W(1), b])
            }
        }
    }
    /// Branch-free symbolic lowering of one instruction (R-SILVM-STEP-SYM).
    fn sym(&mut self, p: &[u64], inp: Val, st: Val, pc: u64) -> R<Val> {
        let mut r: Vec<Val> = (0..16)
            .map(|k| self.vm_proj(0x38, k, st))
            .collect::<R<_>>()?;
        let (mem, w, p1) = (self.vm_proj(0x39, 0, st)?, Val::W, pc.wrapping_add(1));
        let (mut npc, mut nst, mut nmem) = (w(p1), w(0), mem);
        if let Some((op, f, imm)) = decode(p, pc) {
            let (v, d1, d2, c) = ([r[f[2]], r[f[3]], r[f[4]]], f[0], f[1], w(imm));
            match op {
                0..=3 => {
                    let (o, n) = (0x3A + 2 * op as u8, 3 - (op > 1) as usize);
                    (r[d1], r[d2]) = (self.alu(o, &v[..n])?, self.alu(o + 1, &v[..n])?);
                }
                4..=10 => r[d1] = self.alu(0x3E + op as u8, &v[..[1, 2, 2, 2, 2, 2, 3][op - 4]])?,
                11 | 12 => {
                    let b = self.alu(0x3E + op as u8, &v[..2])?;
                    r[d1] = self.b2w(b)?;
                }
                13..=15 => {
                    let src = if op == 13 { inp } else { mem };
                    let ln = self.alu(0x4D, &[src])?;
                    let lt = self.alu(0x4A, &[v[0], ln])?;
                    let ok = self.b2w(lt)?;
                    (npc, nst) = (
                        self.alu(0x48, &[ok, w(p1), w(pc)])?,
                        self.alu(0x48, &[ok, w(0), w(2)])?,
                    );
                    if op == 15 {
                        nmem = self.alu(0x4F, &[mem, v[0], v[1]])?;
                    } else {
                        let g = self.alu(0x4E, &[src, v[0]])?;
                        r[d1] = self.alu(0x48, &[ok, g, r[d1]])?;
                    }
                }
                16 | 17 => r[d1] = self.alu(0x4D, &[if op == 16 { inp } else { mem }])?,
                18 => r[d1] = c,
                19 => npc = self.alu(0x48, &[v[0], c, w(p1)])?,
                _ => (npc, nst) = (w(pc), w(1)),
            }
        } else {
            (npc, nst) = (w(pc), w(2));
        }
        let mut o = alloc::vec![npc, nst];
        (o.extend_from_slice(&r), o.push(nmem));
        self.mk(V::Mk(Rc::new(o)))
    }
    /// R-VM-SUMMARY: digest over closed ground `SILVM_STEP`/`SILVM_EXEC` nodes of frame `f`.
    pub fn vm_summary(&mut self, f: u32, lv: &Lv) -> R<u64> {
        let fr = self.frame(f);
        let (mut h, mut any) = (crate::blake3::Hasher::new_derive("SLIR3:STEP"), false);
        for (i, n) in fr.nodes.iter().enumerate() {
            if !matches!(n.op, 0x51 | 0x52) || fr.mfv[i] != 0 {
                continue;
            }
            self.cur.1 = i as u32;
            let (ks, ro) = match self.vmc.get(&(f, i as u32)).cloned() {
                Some((ks, r)) => (ks, Some(r)),
                None => (
                    (0..crate::wire::arity(n.op).unwrap_or(0))
                        .map(|j| self.eval(f, fr.kid(n, j), 0, lv))
                        .collect::<R<_>>()?,
                    None,
                ),
            };
            let gas = if ks.len() == 4 {
                self.whnf(ks[3])?
            } else {
                Val::W(0)
            };
            if self.slit(ks[0])?.is_none()
                || self.slit(ks[1])?.is_none()
                || !matches!(gas, Val::W(_))
                || self.ground(ks[2])?.is_none()
            {
                continue;
            }
            let r = match ro {
                Some(r) => r,
                None => {
                    let r = self.prim(n.op, n.p, &ks)?;
                    self.vmc.insert((f, i as u32), (ks, r));
                    r
                }
            };
            let Some(g) = self.ground(r)? else { continue };
            any = true;
            (h.update(&(i as u32).to_le_bytes()), h.update(&[n.op]));
            [g.0, g.1]
                .iter()
                .chain(g.2.iter())
                .for_each(|x| h.update(&x.to_le_bytes()));
            h.update(&(g.3.len() as u64).to_le_bytes());
            let mut nh = crate::blake3::Hasher::new_derive("SLIR3:NODE");
            g.3.iter().for_each(|x| nh.update(&x.to_le_bytes()));
            h.update(&nh.finalize());
        }
        let d = h.finalize();
        Ok(if any {
            u64::from_le_bytes(d[..8].try_into().unwrap_or([0; 8]))
        } else {
            0
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::{Frame, Node};

    fn mk_st(c: &mut Chk, pc: u64, r0: Val, r1: u64, r2: u64, mem: Vec<u64>) -> Val {
        let mut v = alloc::vec![Val::W(pc), Val::W(0), r0, Val::W(r1), Val::W(r2)];
        v.extend((3..16).map(|_| Val::W(0)));
        v.push(c.mk(V::Sl(Rc::new(mem))).unwrap());
        c.mk(V::Mk(Rc::new(v))).unwrap()
    }

    #[test]
    fn alu_u_edge_cases() {
        assert_eq!(alu_u(0x3B, &[1 << 63, 1 << 63, 0]), 1);
        assert_eq!(alu_u(0x3D, &[5, 5, 1]), 1);
        assert_eq!(alu_u(0x3D, &[5, 5, 2]), 0);
        assert_eq!(alu_u(0x43, &[1, 4, 0]), 16);
        assert_eq!(alu_u(0x44, &[16, 4, 0]), 1);
        assert_eq!(alu_u(0x4B, &[1, 64, 0]), 0);
    }

    #[test]
    fn charge_fast_and_trace() {
        let mut c = Chk::new();
        c.slc = 5;
        assert!(c.charge(1 << 21).is_ok());
        // step 0: STORE mem[r1] = r2; step 1: MOVI r0 = 42; step 2: HALT
        let p = alloc::vec![
            (15u64 << 58) | (1 << 46) | (2 << 42),
            (18u64 << 58) | 42,
            20u64 << 58
        ];
        let pv = c.mk(V::Sl(Rc::new(p))).unwrap();
        let iv = c.mk(V::Sl(Rc::new(Vec::new()))).unwrap();
        let st = mk_st(&mut c, 0, Val::W(0), 0, 99, alloc::vec![0, 0]);
        let r1 = c.silvm_exec(pv, iv, st, Val::W(1)).unwrap();
        let g1 = c.ground(r1).unwrap().unwrap();
        assert_eq!((g1.0, g1.1, g1.3[0], c.vm), (1, 0, 99, 1));
        c.slc = 0;
        c.vm = 0;
        c.trace = Some((0, 2));
        c.cur = (0, 7);
        let r2 = c.silvm_exec(pv, iv, st, Val::W(5)).unwrap();
        let g2 = c.ground(r2).unwrap().unwrap();
        assert_eq!((g2.0, g2.1, g2.2[0], g2.3[0], c.vm), (2, 1, 42, 99, 3));
        assert!(c.slc >= 2);
        assert_eq!(c.rows.len(), 2);
        assert_eq!((c.rows[0].node, c.rows[0].pc, c.rows[0].op), (7, 0, 15));
        assert_eq!((c.rows[1].pc, c.rows[1].op), (1, 18));
        c.cur = (1, 0);
        c.silvm_exec(pv, iv, st, Val::W(1)).unwrap();
        assert_eq!(c.rows.len(), 2);
    }

    #[test]
    fn sym_step_instructions() {
        let mut c = Chk::new();
        let p = alloc::vec![
            (11u64 << 58) | (1 << 54) | (1 << 42),
            (18u64 << 58) | (3 << 54) | 77
        ];
        let x = c.nvar(WORD, 0).unwrap();
        let st0 = mk_st(&mut c, 0, x, 5, 0, Vec::new());
        let st1 = mk_st(&mut c, 1, x, 5, 0, Vec::new());
        let pv = c.mk(V::Sl(Rc::new(p))).unwrap();
        let iv = c.mk(V::Sl(Rc::new(Vec::new()))).unwrap();
        let o0 = c.silvm_step(pv, iv, st0).unwrap();
        assert_eq!(c.vm_proj(0x36, 0, o0).unwrap(), Val::W(1));
        let v1 = c.vm_proj(0x38, 1, o0).unwrap();
        assert!(matches!(c.v(v1), Some(V::Neu(_, _))));
        let o1 = c.silvm_step(pv, iv, st1).unwrap();
        assert_eq!(c.vm_proj(0x36, 0, o1).unwrap(), Val::W(2));
        assert_eq!(c.vm_proj(0x38, 3, o1).unwrap(), Val::W(77));
        let padd = c
            .mk(V::Sl(Rc::new(alloc::vec![(1u64 << 50) | (1 << 42)])))
            .unwrap();
        let oa = c.silvm_step(padd, iv, st0).unwrap();
        let va = c.vm_proj(0x38, 1, oa).unwrap();
        assert!(matches!(c.v(va), Some(V::Neu(_, _))));
        let stmax = mk_st(&mut c, u64::MAX, x, 0, 0, Vec::new());
        let omax = c.silvm_step(padd, iv, stmax).unwrap();
        assert_eq!(c.vm_proj(0x36, 0, omax).unwrap(), Val::W(u64::MAX));
        assert_eq!(c.vm_proj(0x37, 0, omax).unwrap(), Val::W(2));
    }

    #[test]
    fn vm_summary_requires_all_ground() {
        let mut c = Chk::new();
        let imp_fr = Frame {
            nodes: alloc::vec![Node::new(0x32, 0, 0, 0, 0, 0)],
            ..Frame::default()
        };
        c.frames.push(Rc::new(imp_fr));
        c.imps.push(Imp([0; 32], false, 0, 0, 0, 0));
        c.words = Rc::new(alloc::vec![20u64 << 58]);
        let st = mk_st(&mut c, 0, Val::W(0), 0, 0, Vec::new());
        let V::Mk(_) = c.v(st).unwrap() else {
            unreachable!()
        };
        // Build a frame with OP_SLICE_LIT(0..1), imp(0) as inp, ground st via OP_MK_VM_STATE, and OP_SILVM_STEP
        let mut nodes = alloc::vec![
            Node::new(0x33, 0, 1, 0, 0, 0), // 0: prog = [HALT]
            Node::new(0x31, 0, 0, 0, 0, 0), // 1: word 0
            Node::new(0x33, 0, 0, 0, 0, 0), // 2: empty mem
        ];
        let mut kids = alloc::vec![4u32; 18]; // 18 x node 1 (word 0)
        kids.push(8u32); // node 2 (empty mem)
        nodes.push(Node::new(0x35, 0, 0, 0, 0, 0)); // 3: ground VMState
        kids.extend_from_slice(&[0, 1, 12]); // prog=node0, inp=imp(0), st=node3
        nodes.push(Node::new(0x51, 0, 0, 19, 0, 0)); // 4: SILVM_STEP with non-ground inp
        let mfv = alloc::vec![0; nodes.len()];
        c.frames.push(Rc::new(Frame {
            nodes,
            kids,
            lvls: Vec::new(),
            mfv,
            tr: 0,
            br: 0,
        }));
        let s = c.vm_summary(1, &Rc::new(Vec::new())).unwrap();
        assert_eq!(s, 0);
    }
}
