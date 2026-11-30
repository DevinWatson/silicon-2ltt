// Math Big Bang v2, Stage 1 (realms): exact finite-structure census kernels.
//
//   Kernel family 1A (bit-relation census): any binary relation R on {0..n-1}, n <= 6,
//   is one uint64 bitmask (bit i*n+j means i R j). Every structural property is pure bit-ops.
//   Kernel family 1B (algebra axiom screen): finite algebras (S, o) with a Cayley table of
//   n*n bytes (packed into 64 bytes) and (S, +, *) with two tables (128 bytes), screened
//   against 20 single-operation axioms and 10 cross-operation axioms.
//
// No fractional-number type, literal, or instruction exists in this file.
//
// Device build (AMD Radeon RX 7900 XTX / gfx1100):
//   "C:\Program Files\AMD\ROCm\<version>\bin\hipcc.exe" --genco --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 -std=c++17 -Wall -Wextra -Werror kernels/bb2_realms.hip -o E:\math-big-bang-v2\bin\bb2_realms.hsaco
// Host exact CPU replay build:
//   g++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror -DBB2_HOST_MAIN -static -x c++ kernels/bb2_realms.hip -o E:\math-big-bang-v2\bin\bb2_realms_cpu.exe

#if defined(BB2_HOST_MAIN)
#define DEV static inline
#define KERNEL static inline
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <thread>
#define BB2_GID() (0ULL)
#define BB2_ATOMIC_ADD_U32(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)
static inline void bb2_host_atomic_min_u32(uint32_t* p, uint32_t v) {
    uint32_t cur = __atomic_load_n(p, __ATOMIC_RELAXED);
    while (v < cur && !__atomic_compare_exchange_n(p, &cur, v, true, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {}
}
#define BB2_ATOMIC_MIN_U32(p, v) bb2_host_atomic_min_u32((p), (v))
#else
#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))
typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
#define BB2_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#define BB2_ATOMIC_ADD_U32(p, v) __atomic_fetch_add((p), (v), __ATOMIC_RELAXED)
#define BB2_ATOMIC_MIN_U32(p, v) __atomic_fetch_min((p), (v), __ATOMIC_RELAXED)
#endif

// ---------------------------------------------------------------- hashing (order independent sums)

// ---------------------------------------------------------------- 1A: relation properties
static constexpr uint32_t P_REFLEXIVE = 1u << 0;
static constexpr uint32_t P_SYMMETRIC = 1u << 1;
static constexpr uint32_t P_ANTISYMMETRIC = 1u << 2;
static constexpr uint32_t P_TRANSITIVE = 1u << 3;
static constexpr uint32_t P_TOTAL = 1u << 4;
static constexpr uint32_t P_EQUIVALENCE = 1u << 5;
static constexpr uint32_t P_PREORDER = 1u << 6;
static constexpr uint32_t P_POSET = 1u << 7;
static constexpr uint32_t P_LATTICE = 1u << 8;
static constexpr uint32_t P_DISTRIBUTIVE = 1u << 9;
static constexpr uint32_t P_MODULAR = 1u << 10;
static constexpr uint32_t P_BOOLEAN = 1u << 11;
static constexpr uint32_t P_DAG = 1u << 12;
static constexpr uint32_t P_TOURNAMENT = 1u << 13;
static constexpr uint32_t P_UNDIRECTED = 1u << 14;
static constexpr uint32_t P_TOTAL_ORDER = 1u << 15;
static constexpr uint32_t P_IRREFLEXIVE = 1u << 16;

DEV uint32_t bb2_rel_props(uint64_t R, uint32_t n) {
    const uint32_t full = (1u << n) - 1u;
    uint32_t r[6];
    uint32_t c[6];
    for (uint32_t i = 0; i < n; i++) r[i] = (uint32_t)((R >> (i * n)) & full);
    for (uint32_t j = 0; j < n; j++) {
        uint32_t col = 0;
        for (uint32_t i = 0; i < n; i++) col |= ((r[i] >> j) & 1u) << i;
        c[j] = col;
    }
    bool refl = true, irr = true, sym = true, anti = true, tot = true, trans = true, tourn = true;
    for (uint32_t i = 0; i < n; i++) {
        const uint32_t self = 1u << i;
        if (r[i] & self) irr = false; else refl = false;
        if (r[i] != c[i]) sym = false;
        if (r[i] & c[i] & ~self) anti = false;
        if ((r[i] | c[i] | self) != full) tot = false;
        if (r[i] & c[i]) tourn = false;
        uint32_t m = r[i];
        while (m) {
            const uint32_t j = (uint32_t)__builtin_ctz(m);
            m &= m - 1u;
            if (r[j] & ~r[i]) trans = false;
        }
    }
    tourn = tourn && irr && tot;
    uint32_t cl[6];
    for (uint32_t i = 0; i < n; i++) cl[i] = r[i];
    for (uint32_t k = 0; k < n; k++)
        for (uint32_t i = 0; i < n; i++)
            if ((cl[i] >> k) & 1u) cl[i] |= cl[k];
    bool dag = true;
    for (uint32_t i = 0; i < n; i++)
        if ((cl[i] >> i) & 1u) dag = false;

    uint32_t p = 0;
    if (refl) p |= P_REFLEXIVE;
    if (sym) p |= P_SYMMETRIC;
    if (anti) p |= P_ANTISYMMETRIC;
    if (trans) p |= P_TRANSITIVE;
    if (tot) p |= P_TOTAL;
    if (refl && sym && trans) p |= P_EQUIVALENCE;
    if (refl && trans) p |= P_PREORDER;
    const bool poset = refl && anti && trans;
    if (poset) p |= P_POSET;
    if (poset && tot) p |= P_TOTAL_ORDER;
    if (dag) p |= P_DAG;
    if (tourn) p |= P_TOURNAMENT;
    if (sym && irr) p |= P_UNDIRECTED;
    if (irr) p |= P_IRREFLEXIVE;
    if (!poset) return p;

    uint8_t J[6][6];
    uint8_t M[6][6];
    for (uint32_t i = 0; i < n; i++) {
        for (uint32_t j = 0; j < n; j++) {
            const uint32_t U = r[i] & r[j];
            const uint32_t D = c[i] & c[j];
            uint32_t jn = 255u, mt = 255u;
            uint32_t mm = U;
            while (mm) {
                const uint32_t m2 = (uint32_t)__builtin_ctz(mm);
                mm &= mm - 1u;
                if ((U & ~r[m2]) == 0u) { jn = m2; break; }
            }
            mm = D;
            while (mm) {
                const uint32_t m2 = (uint32_t)__builtin_ctz(mm);
                mm &= mm - 1u;
                if ((D & ~c[m2]) == 0u) { mt = m2; break; }
            }
            if (jn == 255u || mt == 255u) return p;
            J[i][j] = (uint8_t)jn;
            M[i][j] = (uint8_t)mt;
        }
    }
    p |= P_LATTICE;
    bool dist = true, mod = true;
    for (uint32_t x = 0; x < n; x++)
        for (uint32_t y = 0; y < n; y++)
            for (uint32_t z = 0; z < n; z++) {
                if (M[x][J[y][z]] != J[M[x][y]][M[x][z]]) dist = false;
                if (((r[x] >> z) & 1u) && J[x][M[y][z]] != M[J[x][y]][z]) mod = false;
            }
    if (mod) p |= P_MODULAR;
    if (dist) p |= P_DISTRIBUTIVE;
    if (dist) {
        uint32_t bot = 255u, top = 255u;
        for (uint32_t i = 0; i < n; i++) {
            if (r[i] == full) bot = i;
            if (c[i] == full) top = i;
        }
        bool comp = (bot != 255u && top != 255u);
        for (uint32_t x = 0; x < n && comp; x++) {
            bool has = false;
            for (uint32_t y = 0; y < n; y++)
                if (M[x][y] == bot && J[x][y] == top) has = true;
            if (!has) comp = false;
        }
        if (comp) p |= P_BOOLEAN;
    }
    return p;
}

DEV uint64_t bb2_decode_rel(uint64_t idx, uint32_t n, uint32_t mode) {
    if (mode == 0) return idx;
    uint64_t R = 0;
    uint32_t k = 0;
    if (mode == 1) {  // reflexive: diagonal forced, off-diagonal bits from idx
        for (uint32_t i = 0; i < n; i++)
            for (uint32_t j = 0; j < n; j++) {
                if (i == j) R |= 1ULL << (i * n + j);
                else {
                    if ((idx >> k) & 1ULL) R |= 1ULL << (i * n + j);
                    k++;
                }
            }
    } else {  // mode 3: symmetric irreflexive (simple graphs), one bit per unordered pair
        for (uint32_t i = 0; i < n; i++)
            for (uint32_t j = i + 1; j < n; j++) {
                if ((idx >> k) & 1ULL) R |= (1ULL << (i * n + j)) | (1ULL << (j * n + i));
                k++;
            }
    }
    return R;
}

DEV void bb2_census_body(uint64_t gid, uint32_t* out, uint64_t start, uint64_t count, uint32_t n, uint32_t mode) {
    if (gid >= count) return;
    out[gid] = bb2_rel_props(bb2_decode_rel(start + gid, n, mode), n);
}

KERNEL void k_bb2_bitrel_census(uint32_t* out, uint64_t start, uint64_t count, uint32_t n, uint32_t mode) {
    bb2_census_body(BB2_GID(), out, start, count, n, mode);
}

// Ternary poset enumeration: each unordered pair {i<j} is incomparable (0), i<j (1) or j<i (2).
DEV uint64_t bb2_decode_ternary(uint64_t idx, uint32_t n) {
    uint64_t R = 0;
    for (uint32_t i = 0; i < n; i++) R |= 1ULL << (i * n + i);
    for (uint32_t i = 0; i < n; i++)
        for (uint32_t j = i + 1; j < n; j++) {
            const uint32_t d = (uint32_t)(idx % 3ULL);
            idx /= 3ULL;
            if (d == 1u) R |= 1ULL << (i * n + j);
            else if (d == 2u) R |= 1ULL << (j * n + i);
        }
    return R;
}

DEV void bb2_ternary_body(uint64_t gid, uint64_t* out_mask, uint32_t* out_props, uint32_t* counter, uint64_t start,
                          uint64_t count, uint32_t n, uint32_t cap) {
    if (gid >= count) return;
    const uint64_t R = bb2_decode_ternary(start + gid, n);
    const uint32_t p = bb2_rel_props(R, n);
    if (!(p & P_POSET)) return;
    const uint32_t pos = BB2_ATOMIC_ADD_U32(counter, 1u);
    if (pos < cap) {
        out_mask[pos] = R;
        out_props[pos] = p;
    }
}

KERNEL void k_bb2_poset_ternary(uint64_t* out_mask, uint32_t* out_props, uint32_t* counter, uint64_t start,
                                uint64_t count, uint32_t n, uint32_t cap) {
    bb2_ternary_body(BB2_GID(), out_mask, out_props, counter, start, count, n, cap);
}

// ---------------------------------------------------------------- 1B: algebra axioms
enum : uint32_t {
    AX_ASSOC = 0, AX_COMM, AX_IDEM, AX_HAS_LID, AX_HAS_RID, AX_HAS_INV, AX_LEFT_CANCEL, AX_RIGHT_CANCEL,
    AX_MEDIAL, AX_LEFT_SELF_DISTRIB, AX_RIGHT_SELF_DISTRIB, AX_FLEXIBLE, AX_MOUFANG, AX_LEFT_ALT, AX_RIGHT_ALT,
    AX_JORDAN, AX_NILPOTENT_DIAG, AX_INVOLUTIVE_LEFT, AX_HAS_ZERO, AX_CONST_SQUARE, AX_COUNT
};
// cross-operation axioms live at bits 40..49 of the 64-bit two-operation algebra mask
enum : uint32_t {
    X_DISTRIB_L = 0, X_DISTRIB_R, X_ABSORPTION, X_DUAL_DISTRIB_L, X_DUAL_DISTRIB_R, X_ZERO_ANNIHILATES, X_HAS_ONE,
    X_BOUNDED, X_MODULAR_LAW, X_COMPLEMENTED, X_COUNT
};
static constexpr uint32_t BB2_REJECT = 0x80000000u;

DEV bool bb2_has_two_sided_id(const uint8_t* t, uint32_t n, uint32_t* which) {
    for (uint32_t e = 0; e < n; e++) {
        bool ok = true;
        for (uint32_t x = 0; x < n && ok; x++)
            if (t[e * n + x] != x || t[x * n + e] != x) ok = false;
        if (ok) { *which = e; return true; }
    }
    return false;
}
DEV bool bb2_has_zero(const uint8_t* t, uint32_t n, uint32_t* which) {
    for (uint32_t z = 0; z < n; z++) {
        bool ok = true;
        for (uint32_t x = 0; x < n && ok; x++)
            if (t[z * n + x] != z || t[x * n + z] != z) ok = false;
        if (ok) { *which = z; return true; }
    }
    return false;
}

DEV bool bb2_ax(uint32_t k, const uint8_t* t, uint32_t n) {
    uint32_t w = 0;
    switch (k) {
        case AX_ASSOC:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t b = 0; b < n; b++)
                    for (uint32_t c = 0; c < n; c++)
                        if (t[t[a * n + b] * n + c] != t[a * n + t[b * n + c]]) return false;
            return true;
        case AX_COMM:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t b = a + 1; b < n; b++)
                    if (t[a * n + b] != t[b * n + a]) return false;
            return true;
        case AX_IDEM:
            for (uint32_t a = 0; a < n; a++)
                if (t[a * n + a] != a) return false;
            return true;
        case AX_HAS_LID:
            for (uint32_t e = 0; e < n; e++) {
                bool ok = true;
                for (uint32_t x = 0; x < n && ok; x++)
                    if (t[e * n + x] != x) ok = false;
                if (ok) return true;
            }
            return false;
        case AX_HAS_RID:
            for (uint32_t e = 0; e < n; e++) {
                bool ok = true;
                for (uint32_t x = 0; x < n && ok; x++)
                    if (t[x * n + e] != x) ok = false;
                if (ok) return true;
            }
            return false;
        case AX_HAS_INV:
            if (!bb2_has_two_sided_id(t, n, &w)) return false;
            for (uint32_t x = 0; x < n; x++) {
                bool has = false;
                for (uint32_t y = 0; y < n; y++)
                    if (t[x * n + y] == w && t[y * n + x] == w) has = true;
                if (!has) return false;
            }
            return true;
        case AX_LEFT_CANCEL:
            for (uint32_t a = 0; a < n; a++) {
                uint32_t seen = 0;
                for (uint32_t x = 0; x < n; x++) {
                    const uint32_t bit = 1u << t[a * n + x];
                    if (seen & bit) return false;
                    seen |= bit;
                }
            }
            return true;
        case AX_RIGHT_CANCEL:
            for (uint32_t a = 0; a < n; a++) {
                uint32_t seen = 0;
                for (uint32_t x = 0; x < n; x++) {
                    const uint32_t bit = 1u << t[x * n + a];
                    if (seen & bit) return false;
                    seen |= bit;
                }
            }
            return true;
        case AX_MEDIAL:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t b = 0; b < n; b++)
                    for (uint32_t c = 0; c < n; c++)
                        for (uint32_t d = 0; d < n; d++)
                            if (t[t[a * n + b] * n + t[c * n + d]] != t[t[a * n + c] * n + t[b * n + d]]) return false;
            return true;
        case AX_LEFT_SELF_DISTRIB:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t b = 0; b < n; b++)
                    for (uint32_t c = 0; c < n; c++)
                        if (t[a * n + t[b * n + c]] != t[t[a * n + b] * n + t[a * n + c]]) return false;
            return true;
        case AX_RIGHT_SELF_DISTRIB:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t b = 0; b < n; b++)
                    for (uint32_t c = 0; c < n; c++)
                        if (t[t[a * n + b] * n + c] != t[t[a * n + c] * n + t[b * n + c]]) return false;
            return true;
        case AX_FLEXIBLE:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t b = 0; b < n; b++)
                    if (t[a * n + t[b * n + a]] != t[t[a * n + b] * n + a]) return false;
            return true;
        case AX_MOUFANG:
            for (uint32_t x = 0; x < n; x++)
                for (uint32_t y = 0; y < n; y++)
                    for (uint32_t z = 0; z < n; z++)
                        if (t[t[x * n + y] * n + t[z * n + x]] != t[t[x * n + t[y * n + z]] * n + x]) return false;
            return true;
        case AX_LEFT_ALT:
            for (uint32_t x = 0; x < n; x++)
                for (uint32_t y = 0; y < n; y++)
                    if (t[x * n + t[x * n + y]] != t[t[x * n + x] * n + y]) return false;
            return true;
        case AX_RIGHT_ALT:
            for (uint32_t x = 0; x < n; x++)
                for (uint32_t y = 0; y < n; y++)
                    if (t[t[y * n + x] * n + x] != t[y * n + t[x * n + x]]) return false;
            return true;
        case AX_JORDAN:
            for (uint32_t x = 0; x < n; x++) {
                const uint32_t s = t[x * n + x];
                for (uint32_t y = 0; y < n; y++)
                    if (t[t[x * n + y] * n + s] != t[x * n + t[y * n + s]]) return false;
            }
            return true;
        case AX_NILPOTENT_DIAG:
            if (!bb2_has_zero(t, n, &w)) return false;
            for (uint32_t x = 0; x < n; x++)
                if (t[x * n + x] != w) return false;
            return true;
        case AX_INVOLUTIVE_LEFT:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t x = 0; x < n; x++)
                    if (t[a * n + t[a * n + x]] != x) return false;
            return true;
        case AX_HAS_ZERO:
            return bb2_has_zero(t, n, &w);
        case AX_CONST_SQUARE:
            for (uint32_t x = 1; x < n; x++)
                if (t[x * n + x] != t[0]) return false;
            return true;
        default:
            return false;
    }
}

DEV uint32_t bb2_axioms1(const uint8_t* t, uint32_t n, uint32_t req) {
    const uint8_t ord[20] = {AX_IDEM, AX_COMM, AX_CONST_SQUARE, AX_HAS_ZERO, AX_NILPOTENT_DIAG,
                             AX_LEFT_CANCEL, AX_RIGHT_CANCEL, AX_INVOLUTIVE_LEFT, AX_HAS_LID, AX_HAS_RID,
                             AX_HAS_INV, AX_LEFT_ALT, AX_RIGHT_ALT, AX_FLEXIBLE, AX_LEFT_SELF_DISTRIB,
                             AX_RIGHT_SELF_DISTRIB, AX_ASSOC, AX_JORDAN, AX_MEDIAL, AX_MOUFANG};
    uint32_t m = 0;
    for (uint32_t i = 0; i < 20; i++) {
        const uint32_t k = ord[i];
        if ((req >> k) & 1u) {
            if (!bb2_ax(k, t, n)) return BB2_REJECT;
            m |= 1u << k;
        }
    }
    for (uint32_t i = 0; i < 20; i++) {
        const uint32_t k = ord[i];
        if (!((req >> k) & 1u))
            if (bb2_ax(k, t, n)) m |= 1u << k;
    }
    return m;
}

// cross axioms: A is the first operation (+), Mu the second (*)
DEV bool bb2_ax2(uint32_t k, const uint8_t* A, const uint8_t* Mu, uint32_t n) {
    uint32_t z = 0, u = 0;
    switch (k) {
        case X_DISTRIB_L:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t b = 0; b < n; b++)
                    for (uint32_t c = 0; c < n; c++)
                        if (Mu[a * n + A[b * n + c]] != A[Mu[a * n + b] * n + Mu[a * n + c]]) return false;
            return true;
        case X_DISTRIB_R:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t b = 0; b < n; b++)
                    for (uint32_t c = 0; c < n; c++)
                        if (Mu[A[a * n + b] * n + c] != A[Mu[a * n + c] * n + Mu[b * n + c]]) return false;
            return true;
        case X_ABSORPTION:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t b = 0; b < n; b++)
                    if (A[a * n + Mu[a * n + b]] != a || Mu[a * n + A[a * n + b]] != a) return false;
            return true;
        case X_DUAL_DISTRIB_L:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t b = 0; b < n; b++)
                    for (uint32_t c = 0; c < n; c++)
                        if (A[a * n + Mu[b * n + c]] != Mu[A[a * n + b] * n + A[a * n + c]]) return false;
            return true;
        case X_DUAL_DISTRIB_R:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t b = 0; b < n; b++)
                    for (uint32_t c = 0; c < n; c++)
                        if (A[Mu[a * n + b] * n + c] != Mu[A[a * n + c] * n + A[b * n + c]]) return false;
            return true;
        case X_ZERO_ANNIHILATES:
            for (uint32_t e = 0; e < n; e++) {
                bool ok = true;
                for (uint32_t x = 0; x < n && ok; x++)
                    if (A[e * n + x] != x || A[x * n + e] != x || Mu[e * n + x] != e || Mu[x * n + e] != e) ok = false;
                if (ok) return true;
            }
            return false;
        case X_HAS_ONE:
            return bb2_has_two_sided_id(Mu, n, &u);
        case X_BOUNDED:
            return bb2_has_two_sided_id(A, n, &z) && bb2_has_two_sided_id(Mu, n, &u);
        case X_MODULAR_LAW:
            for (uint32_t a = 0; a < n; a++)
                for (uint32_t c = 0; c < n; c++) {
                    if (A[a * n + c] != c) continue;
                    for (uint32_t b = 0; b < n; b++)
                        if (A[a * n + Mu[b * n + c]] != Mu[A[a * n + b] * n + c]) return false;
                }
            return true;
        case X_COMPLEMENTED:
            if (!bb2_has_two_sided_id(A, n, &z) || !bb2_has_two_sided_id(Mu, n, &u)) return false;
            for (uint32_t a = 0; a < n; a++) {
                bool has = false;
                for (uint32_t b = 0; b < n; b++)
                    if (A[a * n + b] == u && Mu[a * n + b] == z) has = true;
                if (!has) return false;
            }
            return true;
        default:
            return false;
    }
}

DEV uint64_t bb2_axioms2(const uint8_t* A, const uint8_t* Mu, uint32_t n, uint64_t req) {
    uint64_t m = 0;
    for (uint32_t j = 0; j < X_COUNT; j++)
        if ((req >> (40 + j)) & 1ULL) {
            if (!bb2_ax2(j, A, Mu, n)) return 0xFFFFFFFFFFFFFFFFULL;
            m |= 1ULL << (40 + j);
        }
    const uint32_t ma = bb2_axioms1(A, n, (uint32_t)(req & 0xFFFFFULL));
    if (ma == BB2_REJECT) return 0xFFFFFFFFFFFFFFFFULL;
    const uint32_t mm = bb2_axioms1(Mu, n, (uint32_t)((req >> 20) & 0xFFFFFULL));
    if (mm == BB2_REJECT) return 0xFFFFFFFFFFFFFFFFULL;
    m |= (uint64_t)ma | ((uint64_t)mm << 20);
    for (uint32_t j = 0; j < X_COUNT; j++)
        if (!((req >> (40 + j)) & 1ULL))
            if (bb2_ax2(j, A, Mu, n)) m |= 1ULL << (40 + j);
    return m;
}

DEV void bb2_decode_table(uint64_t idx, uint32_t n, uint8_t* t) {
    for (uint32_t p = 0; p < n * n; p++) {
        t[p] = (uint8_t)(idx % (uint64_t)n);
        idx /= (uint64_t)n;
    }
}

// 1B-a: enumerate every magma of order n (index = base-n digits of the table), screen, compact survivors.
DEV void bb2_magma_body(uint64_t gid, uint64_t* o_idx, uint32_t* o_mask, uint32_t* counter, uint32_t* hcnt,
                        uint32_t* hfirst, uint64_t start, uint64_t count, uint32_t n, uint32_t req, uint32_t cap,
                        uint32_t hist) {
    if (gid >= count) return;
    const uint64_t idx = start + gid;
    uint8_t t[64];
    bb2_decode_table(idx, n, t);
    const uint32_t m = bb2_axioms1(t, n, req);
    if (m == BB2_REJECT) return;
    if (hist) {
        BB2_ATOMIC_ADD_U32(&hcnt[m & 0xFFFFFu], 1u);
        BB2_ATOMIC_MIN_U32(&hfirst[m & 0xFFFFFu], (uint32_t)idx);
    }
    const uint32_t pos = BB2_ATOMIC_ADD_U32(counter, 1u);
    if (pos < cap) {
        o_idx[pos] = idx;
        o_mask[pos] = m;
    }
}

KERNEL void k_bb2_magma_enum(uint64_t* o_idx, uint32_t* o_mask, uint32_t* counter, uint32_t* hcnt, uint32_t* hfirst,
                             uint64_t start, uint64_t count, uint32_t n, uint32_t req, uint32_t cap, uint32_t hist) {
    bb2_magma_body(BB2_GID(), o_idx, o_mask, counter, hcnt, hfirst, start, count, n, req, cap, hist);
}

// 1B-b: batch screen host-supplied single tables (64 bytes each)
DEV void bb2_batch1_body(uint64_t gid, const uint8_t* tabs, uint32_t* out, uint32_t N, uint32_t n) {
    if (gid >= (uint64_t)N) return;
    uint8_t t[64];
    for (uint32_t i = 0; i < 64; i++) t[i] = tabs[gid * 64ULL + i];
    out[gid] = bb2_axioms1(t, n, 0u);
}

KERNEL void k_bb2_algebra_axiom_screen(const uint8_t* tabs, uint32_t* out, uint32_t N, uint32_t n) {
    bb2_batch1_body(BB2_GID(), tabs, out, N, n);
}

// 1B-c: batch screen host-supplied two-operation tables (128 bytes each: first 64 = +, next 64 = *)
DEV void bb2_batch2_body(uint64_t gid, const uint8_t* tabs, uint64_t* out, uint32_t N, uint32_t n) {
    if (gid >= (uint64_t)N) return;
    uint8_t A[64];
    uint8_t Mu[64];
    for (uint32_t i = 0; i < 64; i++) {
        A[i] = tabs[gid * 128ULL + i];
        Mu[i] = tabs[gid * 128ULL + 64ULL + i];
    }
    out[gid] = bb2_axioms2(A, Mu, n, 0ULL);
}

KERNEL void k_bb2_dual_axiom_screen(const uint8_t* tabs, uint64_t* out, uint32_t N, uint32_t n) {
    bb2_batch2_body(BB2_GID(), tabs, out, N, n);
}

// 1B-d: pairs (+ from a list, * from a list or enumerated as every magma) screened against a required mask
DEV void bb2_dual_enum_body(uint64_t gid, const uint8_t* addtabs, const uint8_t* multabs, uint64_t* o_idx,
                              uint64_t* o_mask, uint32_t* counter, uint64_t start, uint64_t count, uint32_t n,
                              uint64_t nmul_total, uint64_t req, uint32_t cap) {
    if (gid >= count) return;
    const uint64_t idx = start + gid;
    const uint64_t ai = idx / nmul_total;
    const uint64_t mi = idx % nmul_total;
    uint8_t A[64];
    uint8_t Mu[64];
    for (uint32_t i = 0; i < 64; i++) A[i] = addtabs[ai * 64ULL + i];
    if (multabs != 0) {
        for (uint32_t i = 0; i < 64; i++) Mu[i] = multabs[mi * 64ULL + i];
    } else {
        bb2_decode_table(mi, n, Mu);
    }
    const uint64_t m = bb2_axioms2(A, Mu, n, req);
    if (m == 0xFFFFFFFFFFFFFFFFULL) return;
    const uint32_t pos = BB2_ATOMIC_ADD_U32(counter, 1u);
    if (pos < cap) {
        o_idx[pos] = idx;
        o_mask[pos] = m;
    }
}

KERNEL void k_bb2_dual_enum(const uint8_t* addtabs, const uint8_t* multabs, uint64_t* o_idx, uint64_t* o_mask,
                              uint32_t* counter, uint64_t start, uint64_t count, uint32_t n, uint64_t nmul_total,
                              uint64_t req, uint32_t cap) {
    bb2_dual_enum_body(BB2_GID(), addtabs, multabs, o_idx, o_mask, counter, start, count, n, nmul_total, req, cap);
}

// ================================================================ host exact CPU replay
#if defined(BB2_HOST_MAIN)
DEV uint64_t bb2_sm(uint64_t z) {
    z += 0x9E3779B97F4A7C15ULL;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
DEV uint64_t bb2_h2(uint64_t a, uint64_t b) { return bb2_sm(bb2_sm(a) ^ (b * 0xD6E8FEB86659FD93ULL)); }
static constexpr uint32_t P_NUM = 17;
struct Acc {
    uint64_t hash = 0;
    uint64_t count = 0;
    uint64_t pc[P_NUM];
    Acc() { for (uint32_t i = 0; i < P_NUM; i++) pc[i] = 0; }
};

static uint32_t nthreads() {
    const uint32_t h = std::thread::hardware_concurrency();
    return h == 0 ? 4u : (h > 32u ? 32u : h);
}

template <typename F>
static void run_parallel(uint64_t total, std::vector<Acc>& accs, F body) {
    const uint32_t T = nthreads();
    accs.assign(T, Acc());
    std::vector<std::thread> th;
    const uint64_t per = (total + T - 1) / T;
    for (uint32_t t = 0; t < T; t++) {
        th.emplace_back([&, t]() {
            const uint64_t lo = (uint64_t)t * per;
            const uint64_t hi = std::min<uint64_t>(total, lo + per);
            for (uint64_t g = lo; g < hi; g++) body(g, accs[t]);
        });
    }
    for (auto& x : th) x.join();
}

static Acc merged(const std::vector<Acc>& accs) {
    Acc r;
    for (const auto& a : accs) {
        r.hash += a.hash;
        r.count += a.count;
        for (uint32_t i = 0; i < P_NUM; i++) r.pc[i] += a.pc[i];
    }
    return r;
}

static std::vector<uint8_t> read_file(const char* path) {
    std::vector<uint8_t> v;
    FILE* f = std::fopen(path, "rb");
    if (!f) { std::fprintf(stderr, "cannot open %s\n", path); std::exit(2); }
    uint8_t buf[65536];
    size_t got;
    while ((got = std::fread(buf, 1, sizeof buf, f)) > 0) v.insert(v.end(), buf, buf + got);
    std::fclose(f);
    return v;
}

int main(int argc, char** argv) {
    if (argc < 2) { std::fprintf(stderr, "usage: bb2_realms_cpu <cmd> ...\n"); return 2; }
    const std::string cmd = argv[1];
    std::vector<Acc> accs;
    if (cmd == "census" && argc >= 4) {  // census n mode
        const uint32_t n = (uint32_t)std::atoi(argv[2]);
        const uint32_t mode = (uint32_t)std::atoi(argv[3]);
        uint64_t total = 0;
        if (mode == 0) total = 1ULL << (n * n);
        else if (mode == 1) total = 1ULL << (n * n - n);
        else total = 1ULL << (n * (n - 1) / 2);
        run_parallel(total, accs, [&](uint64_t g, Acc& a) {
            const uint32_t p = bb2_rel_props(bb2_decode_rel(g, n, mode), n);
            a.hash += bb2_h2(g, p);
            a.count++;
            for (uint32_t i = 0; i < P_NUM; i++) a.pc[i] += (p >> i) & 1u;
        });
        const Acc r = merged(accs);
        std::printf("CENSUS n=%u mode=%u total=%llu hash=%llu pc=", n, mode, (unsigned long long)total, (unsigned long long)r.hash);
        for (uint32_t i = 0; i < P_NUM; i++) std::printf("%llu%s", (unsigned long long)r.pc[i], i + 1 < P_NUM ? "," : "\n");
        return 0;
    }
    if (cmd == "ternary" && argc >= 3) {  // ternary n
        const uint32_t n = (uint32_t)std::atoi(argv[2]);
        uint64_t total = 1;
        for (uint32_t i = 0; i < n * (n - 1) / 2; i++) total *= 3ULL;
        run_parallel(total, accs, [&](uint64_t g, Acc& a) {
            const uint64_t R = bb2_decode_ternary(g, n);
            const uint32_t p = bb2_rel_props(R, n);
            if (!(p & P_POSET)) return;
            a.hash += bb2_h2(R, p);
            a.count++;
        });
        const Acc r = merged(accs);
        std::printf("TERNARY n=%u total=%llu found=%llu hash=%llu\n", n, (unsigned long long)total,
                    (unsigned long long)r.count, (unsigned long long)r.hash);
        return 0;
    }
    if (cmd == "magma" && argc >= 4) {  // magma n req
        const uint32_t n = (uint32_t)std::atoi(argv[2]);
        const uint32_t req = (uint32_t)std::strtoul(argv[3], 0, 10);
        uint64_t total = 1;
        for (uint32_t i = 0; i < n * n; i++) total *= (uint64_t)n;
        run_parallel(total, accs, [&](uint64_t g, Acc& a) {
            uint8_t t[64];
            bb2_decode_table(g, n, t);
            const uint32_t m = bb2_axioms1(t, n, req);
            if (m == BB2_REJECT) return;
            a.hash += bb2_h2(g, m);
            a.count++;
        });
        const Acc r = merged(accs);
        std::printf("MAGMA n=%u req=%u total=%llu found=%llu hash=%llu\n", n, req, (unsigned long long)total,
                    (unsigned long long)r.count, (unsigned long long)r.hash);
        return 0;
    }
    if (cmd == "batch1" && argc >= 4) {  // batch1 file n
        const std::vector<uint8_t> buf = read_file(argv[2]);
        const uint32_t n = (uint32_t)std::atoi(argv[3]);
        const uint64_t N = buf.size() / 64;
        run_parallel(N, accs, [&](uint64_t g, Acc& a) {
            const uint32_t m = bb2_axioms1(&buf[g * 64], n, 0u);
            a.hash += bb2_h2(g, m);
            a.count++;
        });
        const Acc r = merged(accs);
        std::printf("BATCH1 n=%u N=%llu hash=%llu\n", n, (unsigned long long)N, (unsigned long long)r.hash);
        return 0;
    }
    if (cmd == "batch2" && argc >= 4) {  // batch2 file n
        const std::vector<uint8_t> buf = read_file(argv[2]);
        const uint32_t n = (uint32_t)std::atoi(argv[3]);
        const uint64_t N = buf.size() / 128;
        run_parallel(N, accs, [&](uint64_t g, Acc& a) {
            const uint64_t m = bb2_axioms2(&buf[g * 128], &buf[g * 128 + 64], n, 0ULL);
            a.hash += bb2_h2(g, m);
            a.count++;
        });
        const Acc r = merged(accs);
        std::printf("BATCH2 n=%u N=%llu hash=%llu\n", n, (unsigned long long)N, (unsigned long long)r.hash);
        return 0;
    }
    if (cmd == "dual" && argc >= 6) {  // dual addfile mulfile|- n req
        const std::vector<uint8_t> addb = read_file(argv[2]);
        std::vector<uint8_t> mulb;
        const bool have_mul = std::string(argv[3]) != "-";
        if (have_mul) mulb = read_file(argv[3]);
        const uint32_t n = (uint32_t)std::atoi(argv[4]);
        const uint64_t req = std::strtoull(argv[5], 0, 10);
        const uint64_t nadd = addb.size() / 64;
        uint64_t nmul = 0;
        if (have_mul) nmul = mulb.size() / 64;
        else { nmul = 1; for (uint32_t i = 0; i < n * n; i++) nmul *= (uint64_t)n; }
        const uint64_t total = nadd * nmul;
        run_parallel(total, accs, [&](uint64_t g, Acc& a) {
            const uint64_t ai = g / nmul, mi = g % nmul;
            uint8_t Mu[64];
            if (have_mul) std::memcpy(Mu, &mulb[mi * 64], 64);
            else bb2_decode_table(mi, n, Mu);
            const uint64_t m = bb2_axioms2(&addb[ai * 64], Mu, n, req);
            if (m == 0xFFFFFFFFFFFFFFFFULL) return;
            a.hash += bb2_h2(g, m);
            a.count++;
        });
        const Acc r = merged(accs);
        std::printf("DUAL n=%u req=%llu total=%llu found=%llu hash=%llu\n", n, (unsigned long long)req,
                    (unsigned long long)total, (unsigned long long)r.count, (unsigned long long)r.hash);
        return 0;
    }
    std::fprintf(stderr, "bad command line\n");
    return 2;
}
#endif
