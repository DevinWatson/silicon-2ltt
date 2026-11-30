//! Canonical universe level normal form (2LTT-SILICON-A section 2).
use alloc::vec::Vec;

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Lvl {
    pub c: u32,
    pub t: Vec<(u16, u32)>,
}

impl Lvl {
    pub fn k(c: u32) -> Lvl {
        Lvl { c, t: Vec::new() }
    }
    pub fn param(i: u16) -> Lvl {
        Lvl {
            c: 0,
            t: alloc::vec![(i, 0)],
        }
    }
    /// `level_add_const` with pre-op overflow guards (None = ERR INFER 601).
    pub fn add(&self, n: u32) -> Option<Lvl> {
        let lim = 65534u32.checked_sub(n)?;
        ret_if!(self.c > lim || self.t.iter().any(|&(_, o)| o > lim), None);
        let t: Vec<_> = self.t.iter().map(|&(p, o)| (p, o + n)).collect();
        let c = if t.is_empty() || self.c > 0 {
            self.c + n
        } else {
            0
        };
        Some(Lvl { c, t })
    }
    pub fn succ(&self) -> Option<Lvl> {
        self.add(1)
    }
    pub fn max(&self, o: &Lvl) -> Lvl {
        let (mut t, mut i, mut j) = (Vec::new(), 0, 0);
        while i < self.t.len() || j < o.t.len() {
            match (self.t.get(i), o.t.get(j)) {
                (Some(x), Some(y)) if x.0 == y.0 => {
                    t.push((x.0, x.1.max(y.1)));
                    (i, j) = (i + 1, j + 1);
                }
                (Some(x), y) if y.is_none_or(|y| x.0 < y.0) => {
                    t.push(*x);
                    i += 1;
                }
                _ => {
                    t.push(o.t[j]);
                    j += 1;
                }
            }
        }
        let c = self.c.max(o.c);
        let abs = t.iter().map(|x| x.1).max().is_some_and(|m| c <= m);
        Lvl {
            c: if abs { 0 } else { c },
            t,
        }
    }
    pub fn subst(&self, env: &[Lvl]) -> Option<Lvl> {
        self.t.iter().try_fold(Lvl::k(self.c), |a, &(p, o)| {
            Some(a.max(&env[p as usize].add(o)?))
        })
    }
}
