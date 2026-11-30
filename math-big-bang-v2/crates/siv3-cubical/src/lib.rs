//! Checker B-Cubical: independent clean-room Module-A + Module-B (Cubical + HITs + IM) kernel.
#![no_std]
#![forbid(unsafe_code)]
extern crate alloc;

macro_rules! ret_if {
    ($c:expr, $v:expr) => {
        if $c {
            return $v;
        }
    };
}
macro_rules! bail {
    ($p:pat = $e:expr, $v:expr) => {
        let $p = $e else { return $v };
    };
}
macro_rules! need {
    ($s:ident, $c:expr, $code:expr) => {
        ret_if!($c, Err($s.err($code)))
    };
}
macro_rules! rec_op {
    ($s:ident, $b:block) => {{
        $s.step()?;
        $s.enter()?;
        let r = (|| -> crate::R<_> { $b })();
        $s.leave();
        r
    }};
}

mod ax;
pub mod blake3;
mod conv;
mod cubical;
mod cubical_eval;
mod hits;
pub mod iface;
mod infer;
pub mod lvl;
mod nbe;
mod slab;
mod tm;
mod vm;
mod wire;

use alloc::vec::Vec;
pub use slab::{verify, verify_traced};

/// Checker error: numeric code (phase = `code / 100`), item and node index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Err {
    pub code: u16,
    pub item: u32,
    pub node: u32,
}

impl Err {
    pub fn new(code: u16, item: u32, node: u32) -> Err {
        Err { code, item, node }
    }
    pub fn phase(&self) -> &'static str {
        [
            "", "IO", "HDR", "TLV", "IMPORT", "DAG", "INFER", "CONV", "BUDGET",
        ][self.code as usize / 100]
    }
    /// Process exit code: 1 reject, 2 budget, 3 IO.
    pub fn exit(&self) -> i32 {
        match self.code / 100 {
            1 => 3,
            8 => 2,
            _ => 1,
        }
    }
}

pub type R<T> = Result<T, Err>;

/// Single-pass slab source (each byte is requested at most once).
pub trait SlabRead {
    fn len(&self) -> u64;
    fn read_exact_at(&self, off: u64, buf: &mut [u8]) -> Result<(), ()>;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl SlabRead for [u8] {
    fn len(&self) -> u64 {
        <[u8]>::len(self) as u64
    }
    fn read_exact_at(&self, off: u64, buf: &mut [u8]) -> Result<(), ()> {
        let s = self.get(off as usize..off as usize + buf.len()).ok_or(())?;
        buf.copy_from_slice(s);
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct ItemInfo {
    pub kind: u8,
    pub cid: [u8; 32],
    pub rank: u32,
    pub caps: u64,
    pub ax: u64,
    pub node_count: u32,
    pub vm_summary: u64,
}

#[derive(Clone, Debug)]
pub struct Receipt {
    pub rn: [u8; 32],
    pub merkle: [u8; 32],
    pub items: u32,
    pub vm_steps: u64,
    pub info: Vec<ItemInfo>,
}

/// One executed `SilVM-0` instruction recorded when tracing is enabled.
#[derive(Clone, Debug)]
pub struct TraceRow {
    pub node: u32,
    pub pc: u64,
    pub status: u64,
    pub op: u8,
    pub regs: [u64; 16],
}

#[cfg(test)]
mod tests;
