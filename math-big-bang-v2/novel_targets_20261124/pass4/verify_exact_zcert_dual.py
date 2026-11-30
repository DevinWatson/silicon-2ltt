"""Pass-4 Track A: Standalone Zero-Trust Dual-Compiler (C99 + Rust) Exact 256-Bit Zero-Slack Verifier.

Independently compiles TWO completely separate zero-dependency executables:
  1. `zcert256_c99.exe`  (GCC 13 `gcc -O3 -std=c99`, exact 256-bit signed integer + 512-bit cross-check, zero floats!)
  2. `zcert256_rust.exe` (Rust 1.100 `rustc -O`, exact 256-bit signed integer + 512-bit cross-check, zero floats!)

Both verifiers read ONLY:
  * `tourn_tables_N7.bin` (raw N=7 tournament masks + exact integer flag product tables)
  * `<proof>.zcert`       (exact integer PSD cuts `(a_c > 0, w_c)` and claimed exact rational `p/q`)

Neither trusts Python for `h_num[g]`, `Q_b`, or `tot[g]`: BOTH independently enumerate all `5! = 120`
isomorphic copies of `H` and all `C(7, 5) = 21` 5-subsets of all 456 `N = 7` tournaments from scratch,
check `a_c > 0` for every cut, accumulate `Q_b = sum a_c * w_c * w_c^T` in exact 256-bit two's-complement
integers with explicit overflow traps, evaluate `tot[g]` across all 456 tournaments, and assert the
EXACT ZERO-SLACK identity `max_g tot[g] * q == D_all * p` in exact 512-bit arithmetic!
"""

from __future__ import annotations

import json
import math
import struct
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

PASS3_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass3")
PASS4_DIR = Path(r"E:\math-big-bang-v2\novel_targets_20261124\pass4")
BIN_DIR = PASS4_DIR.joinpath("zcert256_bin")

C99_SRC = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t w[4]; } i256;
typedef struct { uint64_t w[8]; } u512;

static inline i256 i256_from_i64(int64_t v) {
    i256 r;
    r.w[0] = (uint64_t)v;
    uint64_t s = (v < 0) ? UINT64_MAX : 0ULL;
    r.w[1] = s; r.w[2] = s; r.w[3] = s;
    return r;
}

static inline int i256_is_neg(i256 a) { return (a.w[3] >> 63) != 0; }
static inline int i256_is_zero(i256 a) { return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0; }

static inline i256 i256_neg(i256 a) {
    i256 r;
    unsigned __int128 c = 1;
    for (int i = 0; i < 4; i++) {
        c += (unsigned __int128)(~a.w[i]);
        r.w[i] = (uint64_t)c;
        c >>= 64;
    }
    return r;
}

static inline i256 i256_add_checked(i256 a, i256 b) {
    i256 r;
    unsigned __int128 c = 0;
    for (int i = 0; i < 4; i++) {
        c += (unsigned __int128)a.w[i] + (unsigned __int128)b.w[i];
        r.w[i] = (uint64_t)c;
        c >>= 64;
    }
    int sa = i256_is_neg(a), sb = i256_is_neg(b), sr = i256_is_neg(r);
    if (sa == sb && sr != sa) { fprintf(stderr, "FATAL: i256 add overflow\n"); exit(10); }
    return r;
}

static inline int i256_cmp(i256 a, i256 b) {
    int sa = i256_is_neg(a), sb = i256_is_neg(b);
    if (sa != sb) return sa ? -1 : 1;
    for (int i = 3; i >= 0; i--) {
        if (a.w[i] != b.w[i]) return (a.w[i] < b.w[i]) ? -1 : 1;
    }
    return 0;
}

static inline u512 u256_mul_u512(i256 a, i256 b) {
    u512 r;
    memset(&r, 0, sizeof(r));
    for (int i = 0; i < 4; i++) {
        unsigned __int128 carry = 0;
        for (int j = 0; j < 4; j++) {
            unsigned __int128 cur = (unsigned __int128)a.w[i] * (unsigned __int128)b.w[j]
                                  + (unsigned __int128)r.w[i + j] + carry;
            r.w[i + j] = (uint64_t)cur;
            carry = cur >> 64;
        }
        r.w[i + 4] += (uint64_t)carry;
    }
    return r;
}

static inline i256 i256_mul_checked(i256 a, i256 b) {
    int neg = i256_is_neg(a) ^ i256_is_neg(b);
    i256 ua = i256_is_neg(a) ? i256_neg(a) : a;
    i256 ub = i256_is_neg(b) ? i256_neg(b) : b;
    u512 p = u256_mul_u512(ua, ub);
    if ((p.w[4] | p.w[5] | p.w[6] | p.w[7]) != 0 || (p.w[3] >> 63) != 0) {
        fprintf(stderr, "FATAL: i256 mul overflow\n"); exit(11);
    }
    i256 r;
    for (int i = 0; i < 4; i++) r.w[i] = p.w[i];
    return neg ? i256_neg(r) : r;
}

static inline i256 i256_div_u64_exact(i256 a, uint64_t d) {
    if (d == 0 || i256_is_neg(a)) { fprintf(stderr, "FATAL: bad div_u64\n"); exit(12); }
    i256 q;
    unsigned __int128 rem = 0;
    for (int i = 3; i >= 0; i--) {
        unsigned __int128 cur = (rem << 64) | a.w[i];
        q.w[i] = (uint64_t)(cur / d);
        rem = cur % d;
    }
    if (rem != 0) { fprintf(stderr, "FATAL: non-exact division by %llu\n", (unsigned long long)d); exit(13); }
    return q;
}

static uint64_t fnv_mix(uint64_t h, uint64_t x) {
    h ^= x;
    h *= 0x100000001b3ULL;
    return h;
}
static uint64_t fnv_i256(uint64_t h, i256 a) {
    for (int i = 0; i < 4; i++) h = fnv_mix(h, a.w[i]);
    return h;
}

static void read_exact(FILE *f, void *buf, size_t n) {
    if (fread(buf, 1, n, f) != n) { fprintf(stderr, "FATAL: unexpected EOF\n"); exit(20); }
}

static void mask_to_out(int n, uint32_t mask, uint32_t out[8]) {
    for (int i = 0; i < n; i++) out[i] = 0;
    int bit = 0;
    for (int v = 0; v < n; v++) {
        for (int u = 0; u < v; u++) {
            if ((mask >> bit) & 1U) out[u] |= (1U << v);
            else out[v] |= (1U << u);
            bit++;
        }
    }
}

static uint32_t extract_sub(const uint32_t out[8], const int verts[5], int hv) {
    uint32_t m = 0;
    int bit = 0;
    for (int b = 0; b < hv; b++) {
        int vb = verts[b];
        for (int a = 0; a < b; a++) {
            if ((out[verts[a]] >> vb) & 1U) m |= (1U << bit);
            bit++;
        }
    }
    return m;
}

static int next_perm(int *a, int n) {
    int i = n - 2;
    while (i >= 0 && a[i] >= a[i + 1]) i--;
    if (i < 0) return 0;
    int j = n - 1;
    while (a[j] <= a[i]) j--;
    int t = a[i]; a[i] = a[j]; a[j] = t;
    for (int l = i + 1, r = n - 1; l < r; l++, r--) { t = a[l]; a[l] = a[r]; a[r] = t; }
    return 1;
}

typedef struct {
    uint32_t k, m, denom, nnz;
    uint32_t *g_idx, *a, *b;
    int64_t *v;
} Block;

int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "Usage: %s <tourn_tables_N7.bin> <proof.zcert>\n", argv[0]); return 2; }

    /* 1. Load exact flag tables */
    FILE *ft = fopen(argv[1], "rb");
    if (!ft) { fprintf(stderr, "FATAL: cannot open tables\n"); return 3; }
    uint64_t magic_t = 0;
    read_exact(ft, &magic_t, 8);
    if (magic_t != 0x464C414754424C37ULL) { fprintf(stderr, "FATAL: bad table magic\n"); return 4; }
    uint32_t N, num_g, num_blks;
    read_exact(ft, &N, 4); read_exact(ft, &num_g, 4); read_exact(ft, &num_blks, 4);
    uint32_t *graphs = (uint32_t *)malloc(num_g * sizeof(uint32_t));
    read_exact(ft, graphs, num_g * sizeof(uint32_t));
    Block *blks = (Block *)calloc(num_blks, sizeof(Block));
    for (uint32_t bi = 0; bi < num_blks; bi++) {
        uint32_t t_v, tau_mask;
        read_exact(ft, &t_v, 4);
        read_exact(ft, &blks[bi].k, 4);
        read_exact(ft, &tau_mask, 4);
        read_exact(ft, &blks[bi].m, 4);
        read_exact(ft, &blks[bi].denom, 4);
        read_exact(ft, &blks[bi].nnz, 4);
        uint32_t nnz = blks[bi].nnz;
        blks[bi].g_idx = (uint32_t *)malloc(nnz * 4);
        blks[bi].a     = (uint32_t *)malloc(nnz * 4);
        blks[bi].b     = (uint32_t *)malloc(nnz * 4);
        blks[bi].v     = (int64_t  *)malloc(nnz * 8);
        uint32_t cur = 0;
        for (uint32_t g = 0; g < num_g; g++) {
            uint32_t cnt = 0;
            read_exact(ft, &cnt, 4);
            for (uint32_t c = 0; c < cnt; c++) {
                uint16_t aa, bb;
                uint32_t vv;
                read_exact(ft, &aa, 2); read_exact(ft, &bb, 2); read_exact(ft, &vv, 4);
                blks[bi].g_idx[cur] = g; blks[bi].a[cur] = aa; blks[bi].b[cur] = bb; blks[bi].v[cur] = (int64_t)vv;
                cur++;
            }
        }
        if (cur != nnz) { fprintf(stderr, "FATAL: nnz mismatch\n"); return 4; }
    }
    fclose(ft);

    /* 2. Load exact 256-bit certificate */
    FILE *fc = fopen(argv[2], "rb");
    if (!fc) { fprintf(stderr, "FATAL: cannot open zcert\n"); return 5; }
    char magic_c[8];
    read_exact(fc, magic_c, 8);
    if (memcmp(magic_c, "ZCERT256", 8) != 0) { fprintf(stderr, "FATAL: bad zcert magic\n"); return 6; }
    uint32_t hv, h_mask, cert_num_g, num_active;
    read_exact(fc, &hv, 4); read_exact(fc, &h_mask, 4); read_exact(fc, &cert_num_g, 4); read_exact(fc, &num_active, 4);
    if (cert_num_g != num_g || hv != 5 || N != 7) { fprintf(stderr, "FATAL: param mismatch\n"); return 7; }
    i256 target_num, target_den, L_lcm, common_den, D_all;
    read_exact(fc, &target_num, 32);
    read_exact(fc, &target_den, 32);
    read_exact(fc, &L_lcm, 32);
    read_exact(fc, &common_den, 32);
    read_exact(fc, &D_all, 32);

    if (i256_is_neg(target_den) || i256_is_zero(target_den)) { fprintf(stderr, "FATAL: target_den <= 0\n"); return 8; }
    if (i256_is_neg(D_all) || i256_is_zero(D_all)) { fprintf(stderr, "FATAL: D_all <= 0\n"); return 8; }
    i256 D_chk = i256_mul_checked(L_lcm, common_den);
    if (i256_cmp(D_chk, D_all) != 0) { fprintf(stderr, "FATAL: D_all != L_lcm * common_den\n"); return 9; }

    /* 3. Independently compute h_num[g] / C(7,5) = 21 from scratch! */
    uint8_t iso_tab[1024];
    memset(iso_tab, 0, sizeof(iso_tab));
    uint32_t out_h[8];
    mask_to_out(5, h_mask, out_h);
    int perm[5] = {0, 1, 2, 3, 4};
    do {
        uint32_t m = extract_sub(out_h, perm, 5);
        iso_tab[m] = 1;
    } while (next_perm(perm, 5));

    uint64_t h_den = 21;
    i256 h_mult = i256_mul_checked(i256_div_u64_exact(L_lcm, h_den), common_den);
    i256 *tot = (i256 *)calloc(num_g, sizeof(i256));
    for (uint32_t g = 0; g < num_g; g++) {
        uint32_t gout[8];
        mask_to_out(7, graphs[g], gout);
        int64_t cnt = 0;
        int sub[5];
        for (int a = 0; a < 7; a++)
         for (int b = a + 1; b < 7; b++)
          for (int c = b + 1; c < 7; c++)
           for (int d = c + 1; d < 7; d++)
            for (int e = d + 1; e < 7; e++) {
                sub[0]=a; sub[1]=b; sub[2]=c; sub[3]=d; sub[4]=e;
                if (iso_tab[extract_sub(gout, sub, 5)]) cnt++;
            }
        tot[g] = i256_mul_checked(i256_from_i64(cnt), h_mult);
    }

    /* 4. Accumulate every PSD block Q_b = sum a_c * w_c * w_c^T (checking a_c > 0!) */
    uint64_t total_cuts = 0;
    for (uint32_t ai = 0; ai < num_active; ai++) {
        uint32_t b_idx, m_cert, n_cuts;
        read_exact(fc, &b_idx, 4); read_exact(fc, &m_cert, 4); read_exact(fc, &n_cuts, 4);
        if (b_idx >= num_blks || m_cert != blks[b_idx].m) { fprintf(stderr, "FATAL: bad block\n"); return 14; }
        uint32_t m = m_cert;
        i256 *Q = (i256 *)calloc((size_t)m * m, sizeof(i256));
        i256 *w_vec = (i256 *)malloc((size_t)m * sizeof(i256));
        for (uint32_t c = 0; c < n_cuts; c++) {
            i256 ac;
            read_exact(fc, &ac, 32);
            if (i256_is_neg(ac) || i256_is_zero(ac)) { fprintf(stderr, "FATAL: a_c <= 0\n"); return 15; }
            for (uint32_t i = 0; i < m; i++) {
                int64_t lo; int64_t hi;
                read_exact(fc, &lo, 8); read_exact(fc, &hi, 8);
                uint64_t sign = (hi < 0) ? UINT64_MAX : 0ULL;
                w_vec[i].w[0] = (uint64_t)lo; w_vec[i].w[1] = (uint64_t)hi;
                w_vec[i].w[2] = sign; w_vec[i].w[3] = sign;
            }
            for (uint32_t i = 0; i < m; i++) {
                if (i256_is_zero(w_vec[i])) continue;
                i256 awi = i256_mul_checked(ac, w_vec[i]);
                for (uint32_t j = 0; j < m; j++) {
                    if (i256_is_zero(w_vec[j])) continue;
                    i256 prod = i256_mul_checked(awi, w_vec[j]);
                    Q[(size_t)i * m + j] = i256_add_checked(Q[(size_t)i * m + j], prod);
                }
            }
            total_cuts++;
        }
        i256 b_mult = i256_div_u64_exact(L_lcm, blks[b_idx].denom);
        for (uint32_t j = 0; j < blks[b_idx].nnz; j++) {
            uint32_t gi = blks[b_idx].g_idx[j];
            uint32_t aa = blks[b_idx].a[j];
            uint32_t bb = blks[b_idx].b[j];
            int64_t vv  = blks[b_idx].v[j];
            i256 qv = i256_mul_checked(Q[(size_t)aa * m + bb], i256_from_i64(vv));
            i256 term = i256_mul_checked(b_mult, qv);
            tot[gi] = i256_add_checked(tot[gi], term);
        }
        free(Q); free(w_vec);
    }
    fclose(fc);

    /* 5. Exact max_g tot[g] and 512-bit ZERO-SLACK equality max_val * target_den == D_all * target_num */
    i256 max_val = tot[0];
    for (uint32_t g = 1; g < num_g; g++) {
        if (i256_cmp(tot[g], max_val) > 0) max_val = tot[g];
    }
    uint32_t sharp_cnt = 0;
    uint64_t digest = 0xcbf29ce484222325ULL;
    digest = fnv_mix(digest, h_mask);
    digest = fnv_i256(digest, target_num);
    digest = fnv_i256(digest, target_den);
    digest = fnv_i256(digest, D_all);
    digest = fnv_i256(digest, max_val);
    for (uint32_t g = 0; g < num_g; g++) {
        if (i256_cmp(tot[g], max_val) == 0) sharp_cnt++;
        digest = fnv_i256(digest, tot[g]);
    }
    digest = fnv_mix(digest, sharp_cnt);
    digest = fnv_mix(digest, total_cuts);

    if (i256_is_neg(max_val) || i256_is_neg(target_num)) { fprintf(stderr, "FATAL: neg max_val\n"); return 16; }
    u512 lhs = u256_mul_u512(max_val, target_den);
    u512 rhs = u256_mul_u512(D_all, target_num);
    for (int i = 0; i < 8; i++) {
        if (lhs.w[i] != rhs.w[i]) {
            fprintf(stderr, "FATAL: ZERO-SLACK CHECK FAILED (max_val/D_all != target_num/target_den)\n");
            return 17;
        }
    }
    printf("OK_ZCERT256 h_mask=%u cuts=%llu sharp=%u digest=%016llx\n",
           h_mask, (unsigned long long)total_cuts, sharp_cnt, (unsigned long long)digest);
    return 0;
}
"""

RUST_SRC = r"""
use std::env;
use std::fs::File;
use std::io::{BufReader, Read};
use std::process;

#[derive(Clone, Copy, PartialEq, Eq)]
struct I256([u64; 4]);

#[derive(Clone, Copy, PartialEq, Eq)]
struct U512([u64; 8]);

impl I256 {
    const ZERO: I256 = I256([0, 0, 0, 0]);
    fn from_i64(v: i64) -> Self {
        let s = if v < 0 { u64::MAX } else { 0 };
        I256([v as u64, s, s, s])
    }
    fn is_neg(self) -> bool { (self.0[3] >> 63) != 0 }
    fn is_zero(self) -> bool { (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0 }
    fn neg(self) -> Self {
        let mut r = [0u64; 4];
        let mut c: u128 = 1;
        for i in 0..4 {
            c += (!self.0[i]) as u128;
            r[i] = c as u64;
            c >>= 64;
        }
        I256(r)
    }
    fn add_checked(self, b: Self) -> Self {
        let mut r = [0u64; 4];
        let mut c: u128 = 0;
        for i in 0..4 {
            c += self.0[i] as u128 + b.0[i] as u128;
            r[i] = c as u64;
            c >>= 64;
        }
        let res = I256(r);
        let sa = self.is_neg();
        let sb = b.is_neg();
        let sr = res.is_neg();
        if sa == sb && sr != sa { eprintln!("FATAL: i256 add overflow"); process::exit(10); }
        res
    }
    fn cmp_signed(self, b: Self) -> i32 {
        let sa = self.is_neg();
        let sb = b.is_neg();
        if sa != sb { return if sa { -1 } else { 1 }; }
        for i in (0..4).rev() {
            if self.0[i] != b.0[i] { return if self.0[i] < b.0[i] { -1 } else { 1 }; }
        }
        0
    }
    fn mul_u512(self, b: Self) -> U512 {
        let mut r = [0u64; 8];
        for i in 0..4 {
            let mut carry: u128 = 0;
            for j in 0..4 {
                let cur = (self.0[i] as u128) * (b.0[j] as u128) + (r[i + j] as u128) + carry;
                r[i + j] = cur as u64;
                carry = cur >> 64;
            }
            r[i + 4] = r[i + 4].wrapping_add(carry as u64);
        }
        U512(r)
    }
    fn mul_checked(self, b: Self) -> Self {
        let neg = self.is_neg() ^ b.is_neg();
        let ua = if self.is_neg() { self.neg() } else { self };
        let ub = if b.is_neg() { b.neg() } else { b };
        let p = ua.mul_u512(ub);
        if (p.0[4] | p.0[5] | p.0[6] | p.0[7]) != 0 || (p.0[3] >> 63) != 0 {
            eprintln!("FATAL: i256 mul overflow"); process::exit(11);
        }
        let r = I256([p.0[0], p.0[1], p.0[2], p.0[3]]);
        if neg { r.neg() } else { r }
    }
    fn div_u64_exact(self, d: u64) -> Self {
        if d == 0 || self.is_neg() { eprintln!("FATAL: bad div_u64"); process::exit(12); }
        let mut q = [0u64; 4];
        let mut rem: u128 = 0;
        let du = d as u128;
        for i in (0..4).rev() {
            let cur = (rem << 64) | (self.0[i] as u128);
            q[i] = (cur / du) as u64;
            rem = cur % du;
        }
        if rem != 0 { eprintln!("FATAL: non-exact division by {}", d); process::exit(13); }
        I256(q)
    }
}

fn fnv_mix(h: u64, x: u64) -> u64 { (h ^ x).wrapping_mul(0x100000001b3) }
fn fnv_i256(mut h: u64, a: I256) -> u64 { for i in 0..4 { h = fnv_mix(h, a.0[i]); } h }

fn read_u16<R: Read>(r: &mut R) -> u16 { let mut b = [0u8; 2]; r.read_exact(&mut b).unwrap(); u16::from_le_bytes(b) }
fn read_u32<R: Read>(r: &mut R) -> u32 { let mut b = [0u8; 4]; r.read_exact(&mut b).unwrap(); u32::from_le_bytes(b) }
fn read_i64<R: Read>(r: &mut R) -> i64 { let mut b = [0u8; 8]; r.read_exact(&mut b).unwrap(); i64::from_le_bytes(b) }
fn read_i256<R: Read>(r: &mut R) -> I256 {
    let mut w = [0u64; 4];
    for i in 0..4 { let mut b = [0u8; 8]; r.read_exact(&mut b).unwrap(); w[i] = u64::from_le_bytes(b); }
    I256(w)
}

fn mask_to_out(n: usize, mask: u32) -> [u32; 8] {
    let mut out = [0u32; 8];
    let mut bit = 0u32;
    for v in 0..n {
        for u in 0..v {
            if ((mask >> bit) & 1) != 0 { out[u] |= 1u32 << v; } else { out[v] |= 1u32 << u; }
            bit += 1;
        }
    }
    out
}

fn extract_sub(out: &[u32; 8], verts: &[usize; 5]) -> u32 {
    let mut m = 0u32;
    let mut bit = 0u32;
    for b in 0..5 {
        let vb = verts[b];
        for a in 0..b {
            if ((out[verts[a]] >> vb) & 1) != 0 { m |= 1u32 << bit; }
            bit += 1;
        }
    }
    m
}

fn next_perm(a: &mut [usize; 5]) -> bool {
    let mut i = 3isize;
    while i >= 0 && a[i as usize] >= a[(i + 1) as usize] { i -= 1; }
    if i < 0 { return false; }
    let iu = i as usize;
    let mut j = 4usize;
    while a[j] <= a[iu] { j -= 1; }
    a.swap(iu, j);
    a[iu + 1..].reverse();
    true
}

struct Block {
    m: usize,
    denom: u64,
    g_idx: Vec<usize>,
    a: Vec<usize>,
    b: Vec<usize>,
    v: Vec<i64>,
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 { eprintln!("Usage: {} <tables> <zcert>", args[0]); process::exit(2); }

    let mut ft = BufReader::new(File::open(&args[1]).expect("open tables"));
    let mut magic_b = [0u8; 8];
    ft.read_exact(&mut magic_b).unwrap();
    assert_eq!(u64::from_le_bytes(magic_b), 0x464C414754424C37u64);
    let n_v = read_u32(&mut ft) as usize;
    let num_g = read_u32(&mut ft) as usize;
    let num_blks = read_u32(&mut ft) as usize;
    let mut graphs = vec![0u32; num_g];
    for g in 0..num_g { graphs[g] = read_u32(&mut ft); }
    let mut blks = Vec::with_capacity(num_blks);
    for _ in 0..num_blks {
        let _t = read_u32(&mut ft);
        let _k = read_u32(&mut ft);
        let _tm = read_u32(&mut ft);
        let m = read_u32(&mut ft) as usize;
        let denom = read_u32(&mut ft) as u64;
        let nnz = read_u32(&mut ft) as usize;
        let mut g_idx = Vec::with_capacity(nnz);
        let mut a = Vec::with_capacity(nnz);
        let mut b = Vec::with_capacity(nnz);
        let mut v = Vec::with_capacity(nnz);
        for g in 0..num_g {
            let cnt = read_u32(&mut ft) as usize;
            for _ in 0..cnt {
                g_idx.push(g);
                a.push(read_u16(&mut ft) as usize);
                b.push(read_u16(&mut ft) as usize);
                v.push(read_u32(&mut ft) as i64);
            }
        }
        assert_eq!(g_idx.len(), nnz);
        blks.push(Block { m, denom, g_idx, a, b, v });
    }

    let mut fc = BufReader::new(File::open(&args[2]).expect("open zcert"));
    let mut magic_c = [0u8; 8];
    fc.read_exact(&mut magic_c).unwrap();
    assert_eq!(&magic_c, b"ZCERT256");
    let hv = read_u32(&mut fc);
    let h_mask = read_u32(&mut fc);
    let cert_num_g = read_u32(&mut fc) as usize;
    let num_active = read_u32(&mut fc) as usize;
    assert!(cert_num_g == num_g && hv == 5 && n_v == 7);
    let target_num = read_i256(&mut fc);
    let target_den = read_i256(&mut fc);
    let l_lcm = read_i256(&mut fc);
    let common_den = read_i256(&mut fc);
    let d_all = read_i256(&mut fc);
    assert!(!target_den.is_neg() && !target_den.is_zero());
    assert!(!d_all.is_neg() && !d_all.is_zero());
    assert!(l_lcm.mul_checked(common_den) == d_all);

    let mut iso_tab = [0u8; 1024];
    let out_h = mask_to_out(5, h_mask);
    let mut perm = [0usize, 1, 2, 3, 4];
    loop {
        iso_tab[extract_sub(&out_h, &perm) as usize] = 1;
        if !next_perm(&mut perm) { break; }
    }

    let h_mult = l_lcm.div_u64_exact(21).mul_checked(common_den);
    let mut tot = vec![I256::ZERO; num_g];
    for g in 0..num_g {
        let gout = mask_to_out(7, graphs[g]);
        let mut cnt = 0i64;
        for a in 0..7 {
            for b in (a + 1)..7 {
                for c in (b + 1)..7 {
                    for d in (c + 1)..7 {
                        for e in (d + 1)..7 {
                            if iso_tab[extract_sub(&gout, &[a, b, c, d, e]) as usize] != 0 { cnt += 1; }
                        }
                    }
                }
            }
        }
        tot[g] = I256::from_i64(cnt).mul_checked(h_mult);
    }

    let mut total_cuts = 0u64;
    for _ in 0..num_active {
        let b_idx = read_u32(&mut fc) as usize;
        let m_cert = read_u32(&mut fc) as usize;
        let n_cuts = read_u32(&mut fc) as usize;
        assert!(b_idx < num_blks && m_cert == blks[b_idx].m);
        let m = m_cert;
        let mut q = vec![I256::ZERO; m * m];
        let mut w_vec = vec![I256::ZERO; m];
        for _ in 0..n_cuts {
            let ac = read_i256(&mut fc);
            assert!(!ac.is_neg() && !ac.is_zero(), "a_c <= 0");
            for i in 0..m {
                let lo = read_i64(&mut fc);
                let hi = read_i64(&mut fc);
                let sign = if hi < 0 { u64::MAX } else { 0 };
                w_vec[i] = I256([lo as u64, hi as u64, sign, sign]);
            }
            for i in 0..m {
                if w_vec[i].is_zero() { continue; }
                let awi = ac.mul_checked(w_vec[i]);
                for j in 0..m {
                    if w_vec[j].is_zero() { continue; }
                    let prod = awi.mul_checked(w_vec[j]);
                    q[i * m + j] = q[i * m + j].add_checked(prod);
                }
            }
            total_cuts += 1;
        }
        let b_mult = l_lcm.div_u64_exact(blks[b_idx].denom);
        let blk = &blks[b_idx];
        for j in 0..blk.g_idx.len() {
            let gi = blk.g_idx[j];
            let qv = q[blk.a[j] * m + blk.b[j]].mul_checked(I256::from_i64(blk.v[j]));
            tot[gi] = tot[gi].add_checked(b_mult.mul_checked(qv));
        }
    }

    let mut max_val = tot[0];
    for g in 1..num_g {
        if tot[g].cmp_signed(max_val) > 0 { max_val = tot[g]; }
    }
    let mut sharp_cnt = 0u32;
    let mut digest = 0xcbf29ce484222325u64;
    digest = fnv_mix(digest, h_mask as u64);
    digest = fnv_i256(digest, target_num);
    digest = fnv_i256(digest, target_den);
    digest = fnv_i256(digest, d_all);
    digest = fnv_i256(digest, max_val);
    for g in 0..num_g {
        if tot[g] == max_val { sharp_cnt += 1; }
        digest = fnv_i256(digest, tot[g]);
    }
    digest = fnv_mix(digest, sharp_cnt as u64);
    digest = fnv_mix(digest, total_cuts);

    assert!(!max_val.is_neg() && !target_num.is_neg());
    let lhs = max_val.mul_u512(target_den);
    let rhs = d_all.mul_u512(target_num);
    if lhs != rhs {
        eprintln!("FATAL: ZERO-SLACK CHECK FAILED");
        process::exit(17);
    }
    println!("OK_ZCERT256 h_mask={} cuts={} sharp={} digest={:016x}", h_mask, total_cuts, sharp_cnt, digest);
}
"""


def _pack_i256(val: int) -> bytes:
    if val < -(1 << 255) or val >= (1 << 255):
        raise ValueError(f"Value overflows signed 256-bit: bit_length={val.bit_length()}")
    return int(val).to_bytes(32, byteorder="little", signed=True)


def _pack_i128(val: int) -> bytes:
    if val < -(1 << 127) or val >= (1 << 127):
        raise ValueError(f"w_c entry overflows signed 128-bit: bit_length={val.bit_length()}")
    return int(val).to_bytes(16, byteorder="little", signed=True)


def build_dual_zcert256_verifiers() -> Tuple[Path, Path]:
    BIN_DIR.mkdir(parents=True, exist_ok=True)
    c_src = BIN_DIR.joinpath("zcert256_c99.c")
    r_src = BIN_DIR.joinpath("zcert256_rust.rs")
    c_exe = BIN_DIR.joinpath("zcert256_c99.exe")
    r_exe = BIN_DIR.joinpath("zcert256_rust.exe")
    if not c_exe.exists() or c_src.read_text(encoding="utf-8") != C99_SRC if c_src.exists() else True:
        c_src.write_text(C99_SRC, encoding="utf-8")
        subprocess.run(["gcc", "-O3", "-std=c99", "-Wall", "-Wextra", str(c_src), "-o", str(c_exe)], check=True)
    if not r_exe.exists() or r_src.read_text(encoding="utf-8") != RUST_SRC if r_src.exists() else True:
        r_src.write_text(RUST_SRC, encoding="utf-8")
        subprocess.run(["rustc", "-O", str(r_src), "-o", str(r_exe)], check=True)
    return c_exe, r_exe


def write_and_dual_verify_zcert256(
    *,
    tables_bin: Path,
    h_mask: int,
    num_g: int,
    target_val: Fraction,
    L_lcm: int,
    common_den: int,
    D_all: int,
    active_blks: Sequence[int],
    blk_dims: Dict[int, int],
    cuts_by_blk: Dict[int, List[Tuple[int, List[int]]]],
    out_zcert: Path,
) -> Dict[str, Any]:
    out_zcert.parent.mkdir(parents=True, exist_ok=True)
    buf = bytearray()
    buf += b"ZCERT256"
    buf += struct.pack("<IIII", 5, int(h_mask), int(num_g), len(active_blks))
    buf += _pack_i256(int(target_val.numerator))
    buf += _pack_i256(int(target_val.denominator))
    buf += _pack_i256(int(L_lcm))
    buf += _pack_i256(int(common_den))
    buf += _pack_i256(int(D_all))
    for b_idx in active_blks:
        m = int(blk_dims[b_idx])
        cuts = cuts_by_blk[b_idx]
        buf += struct.pack("<III", int(b_idx), m, len(cuts))
        for ac, w_int in cuts:
            assert ac > 0 and len(w_int) == m
            buf += _pack_i256(int(ac))
            for wi in w_int:
                buf += _pack_i128(int(wi))
    out_zcert.write_bytes(bytes(buf))

    c_exe, r_exe = build_dual_zcert256_verifiers()
    rc = subprocess.run([str(c_exe), str(tables_bin), str(out_zcert)], capture_output=True, text=True, check=True)
    rr = subprocess.run([str(r_exe), str(tables_bin), str(out_zcert)], capture_output=True, text=True, check=True)
    out_c = rc.stdout.strip()
    out_r = rr.stdout.strip()
    if out_c != out_r or not out_c.startswith("OK_ZCERT256"):
        raise RuntimeError(f"DUAL C99/RUST ZCERT256 MISMATCH! c99={out_c!r} rust={out_r!r}")
    return {
        "zcert_path": str(out_zcert),
        "zcert_bytes": len(buf),
        "c99_rust_match": True,
        "verify_line": f"C99==Rust: {out_c}",
    }


if __name__ == "__main__":
    c_exe, r_exe = build_dual_zcert256_verifiers()
    print(f"Built dual exact 256-bit zero-slack verifiers:\n  C99 : {c_exe}\n  Rust: {r_exe}", flush=True)
