//! De Morgan interval `IVal` and CCHM face lattice `FaceVal` (2LTT-SILICON-B section 3).
use alloc::vec::Vec;

pub const MAX_ICTX_LEN: u32 = 32;
pub const MAX_DNF_CLAUSES: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub struct ICube {
    pub pos: u32,
    pub neg: u32,
}

impl ICube {
    pub fn subsumes(self, other: ICube) -> bool {
        (self.pos & other.pos) == self.pos && (self.neg & other.neg) == self.neg
    }
}

/// Canonical DNF in the free De Morgan algebra over `{x_0 .. x_31}` (`<= 64` clauses).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct IVal(pub Vec<ICube>);

fn norm_icubes(mut cubes: Vec<ICube>) -> Result<IVal, u16> {
    cubes.sort_unstable();
    cubes.dedup();
    let mut keep = Vec::with_capacity(cubes.len().min(MAX_DNF_CLAUSES));
    for (i, &c) in cubes.iter().enumerate() {
        let subsumed = cubes
            .iter()
            .enumerate()
            .any(|(j, &o)| i != j && o.subsumes(c));
        if !subsumed {
            keep.push(c);
        }
    }
    if keep.len() > MAX_DNF_CLAUSES {
        return Err(802);
    }
    Ok(IVal(keep))
}

impl IVal {
    pub fn zero() -> IVal {
        IVal(Vec::new())
    }
    pub fn one() -> IVal {
        IVal(alloc::vec![ICube { pos: 0, neg: 0 }])
    }
    pub fn atom(k: u32) -> IVal {
        if k >= 32 {
            return IVal::zero();
        }
        IVal(alloc::vec![ICube {
            pos: 1u32 << k,
            neg: 0
        }])
    }
    pub fn neg_atom(k: u32) -> IVal {
        if k >= 32 {
            return IVal::zero();
        }
        IVal(alloc::vec![ICube {
            pos: 0,
            neg: 1u32 << k
        }])
    }
    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }
    pub fn is_one(&self) -> bool {
        self.0.len() == 1 && self.0[0].pos == 0 && self.0[0].neg == 0
    }
    pub fn imax(&self, other: &IVal) -> Result<IVal, u16> {
        if self.is_one() || other.is_one() {
            return Ok(IVal::one());
        }
        if self.is_zero() {
            return Ok(other.clone());
        }
        if other.is_zero() {
            return Ok(self.clone());
        }
        let mut all = Vec::with_capacity(self.0.len() + other.0.len());
        all.extend_from_slice(&self.0);
        all.extend_from_slice(&other.0);
        norm_icubes(all)
    }
    pub fn imin(&self, other: &IVal) -> Result<IVal, u16> {
        if self.is_zero() || other.is_zero() {
            return Ok(IVal::zero());
        }
        if self.is_one() {
            return Ok(other.clone());
        }
        if other.is_one() {
            return Ok(self.clone());
        }
        let mut all = Vec::with_capacity(self.0.len() * other.0.len());
        for &a in &self.0 {
            for &b in &other.0 {
                all.push(ICube {
                    pos: a.pos | b.pos,
                    neg: a.neg | b.neg,
                });
            }
        }
        norm_icubes(all)
    }
    pub fn irev(&self) -> Result<IVal, u16> {
        if self.is_zero() {
            return Ok(IVal::one());
        }
        if self.is_one() {
            return Ok(IVal::zero());
        }
        let mut acc = IVal::one();
        for &c in &self.0 {
            let mut disj = Vec::new();
            for k in 0..32 {
                if (c.neg >> k) & 1 == 1 {
                    disj.push(ICube {
                        pos: 1u32 << k,
                        neg: 0,
                    });
                }
                if (c.pos >> k) & 1 == 1 {
                    disj.push(ICube {
                        pos: 0,
                        neg: 1u32 << k,
                    });
                }
            }
            let clause = norm_icubes(disj)?;
            acc = acc.imin(&clause)?;
        }
        Ok(acc)
    }
    pub fn act_cube(&self, sub: FaceCube) -> Result<IVal, u16> {
        if self.is_zero() || self.is_one() || (sub.zero == 0 && sub.one == 0) {
            return Ok(self.clone());
        }
        let mut out = Vec::with_capacity(self.0.len());
        for &c in &self.0 {
            if (c.pos & sub.zero) != 0 || (c.neg & sub.one) != 0 {
                continue;
            }
            out.push(ICube {
                pos: c.pos & !sub.one,
                neg: c.neg & !sub.zero,
            });
        }
        norm_icubes(out)
    }
    pub fn subst_dim(&self, dim: u32, r: &IVal) -> Result<IVal, u16> {
        if self.is_zero() || self.is_one() || dim >= 32 {
            return Ok(self.clone());
        }
        let mask = 1u32 << dim;
        if self.0.iter().all(|c| ((c.pos | c.neg) & mask) == 0) {
            return Ok(self.clone());
        }
        if r.is_zero() {
            return self.act_cube(FaceCube { zero: mask, one: 0 });
        }
        if r.is_one() {
            return self.act_cube(FaceCube { zero: 0, one: mask });
        }
        let r_neg = r.irev()?;
        let mut acc = IVal::zero();
        for &c in &self.0 {
            let mut term = IVal(alloc::vec![ICube {
                pos: c.pos & !mask,
                neg: c.neg & !mask,
            }]);
            if (c.pos & mask) != 0 {
                term = term.imin(r)?;
            }
            if (c.neg & mask) != 0 {
                term = term.imin(&r_neg)?;
            }
            acc = acc.imax(&term)?;
        }
        Ok(acc)
    }
    pub fn dims(&self) -> u32 {
        self.0.iter().fold(0u32, |acc, c| acc | c.pos | c.neg)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub struct FaceCube {
    pub zero: u32,
    pub one: u32,
}

impl FaceCube {
    pub fn subsumes(self, other: FaceCube) -> bool {
        (self.zero & other.zero) == self.zero && (self.one & other.one) == self.one
    }
}

/// Canonical DNF in CCHM distributive face lattice (`<= 64` consistent cubes).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct FaceVal(pub Vec<FaceCube>);

fn norm_fcubes(mut cubes: Vec<FaceCube>) -> Result<FaceVal, u16> {
    cubes.retain(|c| (c.zero & c.one) == 0);
    cubes.sort_unstable();
    cubes.dedup();
    let mut keep = Vec::with_capacity(cubes.len().min(MAX_DNF_CLAUSES));
    for (i, &c) in cubes.iter().enumerate() {
        let subsumed = cubes
            .iter()
            .enumerate()
            .any(|(j, &o)| i != j && o.subsumes(c));
        if !subsumed {
            keep.push(c);
        }
    }
    if keep.len() > MAX_DNF_CLAUSES {
        return Err(802);
    }
    Ok(FaceVal(keep))
}

impl FaceVal {
    pub fn bot() -> FaceVal {
        FaceVal(Vec::new())
    }
    pub fn top() -> FaceVal {
        FaceVal(alloc::vec![FaceCube { zero: 0, one: 0 }])
    }
    pub fn is_bot(&self) -> bool {
        self.0.is_empty()
    }
    pub fn is_top(&self) -> bool {
        self.0.len() == 1 && self.0[0].zero == 0 && self.0[0].one == 0
    }
    pub fn eq1(r: &IVal) -> Result<FaceVal, u16> {
        let cubes: Vec<FaceCube> =
            r.0.iter()
                .filter(|c| (c.pos & c.neg) == 0)
                .map(|c| FaceCube {
                    zero: c.neg,
                    one: c.pos,
                })
                .collect();
        norm_fcubes(cubes)
    }
    pub fn eq0(r: &IVal) -> Result<FaceVal, u16> {
        FaceVal::eq1(&r.irev()?)
    }
    pub fn or(&self, other: &FaceVal) -> Result<FaceVal, u16> {
        if self.is_top() || other.is_top() {
            return Ok(FaceVal::top());
        }
        if self.is_bot() {
            return Ok(other.clone());
        }
        if other.is_bot() {
            return Ok(self.clone());
        }
        let mut all = Vec::with_capacity(self.0.len() + other.0.len());
        all.extend_from_slice(&self.0);
        all.extend_from_slice(&other.0);
        norm_fcubes(all)
    }
    pub fn and(&self, other: &FaceVal) -> Result<FaceVal, u16> {
        if self.is_bot() || other.is_bot() {
            return Ok(FaceVal::bot());
        }
        if self.is_top() {
            return Ok(other.clone());
        }
        if other.is_top() {
            return Ok(self.clone());
        }
        let mut all = Vec::with_capacity(self.0.len() * other.0.len());
        for &a in &self.0 {
            for &b in &other.0 {
                let z = a.zero | b.zero;
                let o = a.one | b.one;
                if (z & o) == 0 {
                    all.push(FaceCube { zero: z, one: o });
                }
            }
        }
        norm_fcubes(all)
    }
    pub fn act_cube(&self, sub: FaceCube) -> Result<FaceVal, u16> {
        if self.is_bot() || self.is_top() || (sub.zero == 0 && sub.one == 0) {
            return Ok(self.clone());
        }
        let mut out = Vec::with_capacity(self.0.len());
        for &c in &self.0 {
            if (c.zero & sub.one) != 0 || (c.one & sub.zero) != 0 {
                continue;
            }
            out.push(FaceCube {
                zero: c.zero & !sub.zero,
                one: c.one & !sub.one,
            });
        }
        norm_fcubes(out)
    }
    pub fn forall_dim(&self, dim_lvl: u32) -> FaceVal {
        if dim_lvl >= 32 {
            return self.clone();
        }
        let mask = 1u32 << dim_lvl;
        FaceVal(
            self.0
                .iter()
                .copied()
                .filter(|c| ((c.zero | c.one) & mask) == 0)
                .collect(),
        )
    }
    pub fn subst_dim(&self, dim: u32, r: &IVal) -> Result<FaceVal, u16> {
        if self.is_bot() || self.is_top() || dim >= 32 {
            return Ok(self.clone());
        }
        let mask = 1u32 << dim;
        if self.0.iter().all(|c| ((c.zero | c.one) & mask) == 0) {
            return Ok(self.clone());
        }
        if r.is_zero() {
            return self.act_cube(FaceCube { zero: mask, one: 0 });
        }
        if r.is_one() {
            return self.act_cube(FaceCube { zero: 0, one: mask });
        }
        let f0 = FaceVal::eq0(r)?;
        let f1 = FaceVal::eq1(r)?;
        let mut acc = FaceVal::bot();
        for &c in &self.0 {
            let mut term = FaceVal(alloc::vec![FaceCube {
                zero: c.zero & !mask,
                one: c.one & !mask,
            }]);
            if (c.zero & mask) != 0 {
                term = term.and(&f0)?;
            }
            if (c.one & mask) != 0 {
                term = term.and(&f1)?;
            }
            acc = acc.or(&term)?;
        }
        Ok(acc)
    }
}
