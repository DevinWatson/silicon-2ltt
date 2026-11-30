//! Official BLAKE3-256 (hash, keyed_hash, derive_key), streaming.
use alloc::vec::Vec;

const IV: [u32; 8] = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];
const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
#[rustfmt::skip]
const COLS: [[usize; 4]; 8] = [
    [0,4,8,12],[1,5,9,13],[2,6,10,14],[3,7,11,15],[0,5,10,15],[1,6,11,12],[2,7,8,13],[3,4,9,14],
];

fn g(s: &mut [u32; 16], q: [usize; 4], x: u32, y: u32) {
    let [a, b, c, d] = q;
    for (v, r1, r2) in [(x, 16, 12), (y, 8, 7)] {
        s[a] = s[a].wrapping_add(s[b]).wrapping_add(v);
        s[d] = (s[d] ^ s[a]).rotate_right(r1);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_right(r2);
    }
}

fn compress(cv: &[u32; 8], blk: &[u32; 16], ctr: u64, len: u32, fl: u32) -> [u32; 16] {
    let mut s = [0u32; 16];
    s[..8].copy_from_slice(cv);
    s[8..12].copy_from_slice(&IV[..4]);
    s[12..].copy_from_slice(&[ctr as u32, (ctr >> 32) as u32, len, fl]);
    let mut m = *blk;
    for r in 0..7 {
        COLS.iter()
            .enumerate()
            .for_each(|(i, &q)| g(&mut s, q, m[2 * i], m[2 * i + 1]));
        if r < 6 {
            m = core::array::from_fn(|i| m[PERM[i]]);
        }
    }
    (0..8).for_each(|i| {
        s[i] ^= s[i + 8];
        s[i + 8] ^= cv[i];
    });
    s
}

fn words(b: &[u8]) -> [u32; 16] {
    core::array::from_fn(|i| {
        let mut x = [0u8; 4];
        if let Some(c) = b.chunks(4).nth(i) {
            x[..c.len()].copy_from_slice(c);
        }
        u32::from_le_bytes(x)
    })
}

type Out = ([u32; 8], [u32; 16], u64, u32, u32);
fn chain(o: Out) -> [u32; 8] {
    compress(&o.0, &o.1, o.2, o.3, o.4)[..8]
        .try_into()
        .unwrap_or([0; 8])
}

fn parent(l: &[u32; 8], r: &[u32; 8], key: &[u32; 8], fl: u32) -> Out {
    let mut blk = [0u32; 16];
    (blk[..8].copy_from_slice(l), blk[8..].copy_from_slice(r));
    (*key, blk, 0, 64, 4 | fl)
}

/// Streaming BLAKE3-256 hasher.
pub struct Hasher {
    key: [u32; 8],
    fl: u32,
    cv: [u32; 8],
    ctr: u64,
    buf: [u8; 64],
    bl: usize,
    blocks: u32,
    stack: Vec<[u32; 8]>,
}

impl Hasher {
    fn raw(key: [u32; 8], fl: u32) -> Hasher {
        Hasher {
            key,
            fl,
            cv: key,
            ctr: 0,
            buf: [0; 64],
            bl: 0,
            blocks: 0,
            stack: Vec::new(),
        }
    }
    pub fn new() -> Hasher {
        Hasher::raw(IV, 0)
    }
    pub fn new_keyed(key: &[u8; 32]) -> Hasher {
        let k = core::array::from_fn(|i| {
            u32::from_le_bytes(key[4 * i..4 * i + 4].try_into().unwrap_or([0; 4]))
        });
        Hasher::raw(k, 16)
    }
    pub fn new_derive(ctx: &str) -> Hasher {
        let mut h = Hasher::raw(IV, 32);
        h.update(ctx.as_bytes());
        let mut h2 = Hasher::new_keyed(&h.finalize());
        h2.fl = 64;
        h2
    }
    pub fn update(&mut self, mut inp: &[u8]) {
        while !inp.is_empty() {
            if 64 * self.blocks as usize + self.bl == 1024 {
                let mut c = chain(self.chunk_out());
                self.ctr += 1;
                let mut t = self.ctr;
                while t & 1 == 0 {
                    c = chain(parent(
                        &self.stack.pop().unwrap_or(self.key),
                        &c,
                        &self.key,
                        self.fl,
                    ));
                    t >>= 1;
                }
                self.stack.push(c);
                (self.cv, self.bl, self.blocks, self.buf) = (self.key, 0, 0, [0; 64]);
            }
            if self.bl == 64 {
                let o = compress(
                    &self.cv,
                    &words(&self.buf),
                    self.ctr,
                    64,
                    self.fl | (self.blocks == 0) as u32,
                );
                self.cv.copy_from_slice(&o[..8]);
                (self.blocks, self.bl, self.buf) = (self.blocks + 1, 0, [0; 64]);
            }
            let n = (64 - self.bl).min(inp.len());
            self.buf[self.bl..self.bl + n].copy_from_slice(&inp[..n]);
            self.bl += n;
            inp = &inp[n..];
        }
    }
    fn chunk_out(&self) -> Out {
        (
            self.cv,
            words(&self.buf),
            self.ctr,
            self.bl as u32,
            self.fl | (self.blocks == 0) as u32 | 2,
        )
    }
    pub fn finalize(&self) -> [u8; 32] {
        let mut o = self.chunk_out();
        for l in self.stack.iter().rev() {
            o = parent(l, &chain(o), &self.key, self.fl);
        }
        let w = compress(&o.0, &o.1, o.2, o.3, o.4 | 8);
        let mut r = [0u8; 32];
        w[..8]
            .iter()
            .enumerate()
            .for_each(|(i, x)| r[4 * i..4 * i + 4].copy_from_slice(&x.to_le_bytes()));
        r
    }
}

impl Default for Hasher {
    fn default() -> Self {
        Hasher::new()
    }
}

pub fn hash(d: &[u8]) -> [u8; 32] {
    let mut h = Hasher::new();
    h.update(d);
    h.finalize()
}
pub fn keyed(k: &[u8; 32], d: &[u8]) -> [u8; 32] {
    keyed_parts(k, &[d])
}
pub fn keyed_parts(k: &[u8; 32], ps: &[&[u8]]) -> [u8; 32] {
    let mut h = Hasher::new_keyed(k);
    ps.iter().for_each(|p| h.update(p));
    h.finalize()
}
pub fn derive(ctx: &str, d: &[u8]) -> [u8; 32] {
    derive_parts(ctx, &[d])
}
pub fn derive_parts(ctx: &str, ps: &[&[u8]]) -> [u8; 32] {
    let mut h = Hasher::new_derive(ctx);
    ps.iter().for_each(|p| h.update(p));
    h.finalize()
}
