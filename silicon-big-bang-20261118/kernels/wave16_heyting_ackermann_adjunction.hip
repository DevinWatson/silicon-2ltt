// Pure-Silicon Mathematical "Big Bang" — Wave 16 (Epochs 51..52) Kernel Suite
// (`kernels/wave16_heyting_ackermann_adjunction.hip`: Finite Heyting Algebras
// Separating Intuitionistic from Classical Logic, Squarefree Divisor Booleanity,
// Ackermann Growth Hierarchy, Turing Diagonalization & Categorical Adjunctions).
//
// Zero non-integer types or instructions exist anywhere in this file.
// Note: Finite and fixed-width results say nothing about the zeros of zeta(s) over Q.

#if defined(BB_HOST_MAIN)
#define DEV static inline
#define KERNEL
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#define BB_GID() (0ULL)
#else
#define DEV static inline __attribute__((device))
#define KERNEL extern "C" __attribute__((global, amdgpu_flat_work_group_size(256, 256)))
typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
#define BB_GID() ((uint64_t)__builtin_amdgcn_workgroup_id_x() * 256ULL + (uint64_t)__builtin_amdgcn_workitem_id_x())
#endif

// ===========================================================================
// Kernel 16A: Finite Heyting Algebras (`|H| <= 16`, `512` algebras across
// Divisor Lattices `D_N`, Alexandrov Open-Set Topologies `O(X)` & Booleans):
//   - Synthesizes Heyting implication `(a => b) = max { c : (c ^ a) <= b }`
//     and intuitionistic negation `~a = (a => bot)` directly from partial order!
//   - Verifies 100% Intuitionistic Tautologies (Modus Ponens, `a <= ~~a`,
//     Brouwer `~~~a == ~a`, Glivenko `~~(a v ~a) == top`) vs Classical
//     Excluded Middle `a v ~a == top` (which on `D_N` holds IFF `N` is squarefree!).
// ===========================================================================
struct W16aHeytingIn {
    uint32_t n_elems;          // 2..16 (`0` = bottom, `n_elems - 1` = top)
    uint32_t family_kind;      // 0 = Boolean, 1 = Divisor Lattice `D_N`, 2 = Topology `O(X)`
    uint32_t param_N;          // `N` for `D_N`, or preload mask
    uint32_t is_squarefree_N;  // for `D_N`: `1` iff `mu(N) != 0`
    uint16_t le_mask[16];      // `bit j` of `le_mask[i]` is 1 iff `i <= j`
};
static_assert(sizeof(W16aHeytingIn) == 48, "W16aHeytingIn must be 48 bytes");

struct W16aHeytingOut {
    uint32_t intuitionistic_laws_ok;  // Modus Ponens + residuation + `a<=~~a` + `~~~a==~a` + Glivenko!
    uint32_t excluded_middle_holds;   // `1` iff `∀ a, a v ~a == top`
    uint32_t double_neg_elim_holds;   // `1` iff `∀ a, ~~a == a`
    uint32_t em_iff_dne_ok;           // `excluded_middle_holds == double_neg_elim_holds`
    uint32_t divisor_sqfree_match_ok; // for `D_N`: `excluded_middle_holds == is_squarefree_N`!
    uint32_t glivenko_holds;          // `1` iff `∀ a, ~~(a v ~a) == top`
    uint32_t bivalence_failures;      // count of elements `a` with `(a v ~a) != top`
    uint32_t pad;
};
static_assert(sizeof(W16aHeytingOut) == 32, "W16aHeytingOut must be 32 bytes");

struct ParamsW16a {
    const W16aHeytingIn* items;
    W16aHeytingOut*      out;
    uint32_t             n_items;
    uint32_t             pad;
};

KERNEL void k_w16a_heyting_vs_boolean(ParamsW16a p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_items; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_items) {
#endif
        const W16aHeytingIn in = p.items[gid];
        uint32_t n = in.n_elems;
        uint32_t bot = 0u;
        uint32_t top = n - 1u;

        auto le = [&](uint32_t a, uint32_t b) -> bool {
            return ((in.le_mask[a] >> b) & 1u) != 0u;
        };

        // Synthesize meet `a ^ b` (greatest lower bound), join `a v b` (least upper bound),
        // and Heyting implication `a => b` (greatest `c` with `(c ^ a) <= b`)!
        uint8_t meet_t[16][16] = {};
        uint8_t join_t[16][16] = {};
        uint8_t impl_t[16][16] = {};

        bool lattice_ok = true;
        for (uint32_t a = 0u; a < n; ++a) {
            for (uint32_t b = 0u; b < n; ++b) {
                // Meet: element `m <= a, m <= b` such that all common lower bounds `z <= m`
                int32_t best_m = -1;
                for (uint32_t m = 0u; m < n; ++m) {
                    if (!le(m, a) || !le(m, b)) continue;
                    bool greatest = true;
                    for (uint32_t z = 0u; z < n; ++z) {
                        if (le(z, a) && le(z, b) && !le(z, m)) { greatest = false; break; }
                    }
                    if (greatest) { best_m = (int32_t)m; break; }
                }
                // Join: element `j >= a, j >= b` such that all common upper bounds `z >= j`
                int32_t best_j = -1;
                for (uint32_t j = 0u; j < n; ++j) {
                    if (!le(a, j) || !le(b, j)) continue;
                    bool least = true;
                    for (uint32_t z = 0u; z < n; ++z) {
                        if (le(a, z) && le(b, z) && !le(j, z)) { least = false; break; }
                    }
                    if (least) { best_j = (int32_t)j; break; }
                }
                if (best_m < 0 || best_j < 0) { lattice_ok = false; best_m = 0; best_j = 0; }
                meet_t[a][b] = (uint8_t)best_m;
                join_t[a][b] = (uint8_t)best_j;
            }
        }

        for (uint32_t a = 0u; a < n; ++a) {
            for (uint32_t b = 0u; b < n; ++b) {
                int32_t best_c = -1;
                for (uint32_t c = 0u; c < n; ++c) {
                    if (!le(meet_t[c][a], b)) continue;
                    bool greatest = true;
                    for (uint32_t z = 0u; z < n; ++z) {
                        if (le(meet_t[z][a], b) && !le(z, c)) { greatest = false; break; }
                    }
                    if (greatest) { best_c = (int32_t)c; break; }
                }
                if (best_c < 0) { lattice_ok = false; best_c = 0; }
                impl_t[a][b] = (uint8_t)best_c;
            }
        }

        uint8_t neg_t[16] = {};
        for (uint32_t a = 0u; a < n; ++a) neg_t[a] = impl_t[a][bot];

        // Verify Heyting residuation `le(meet(c, a), b) <=> le(c, impl(a, b))` & intuitionistic laws!
        bool resid_ok = lattice_ok;
        for (uint32_t a = 0u; a < n && resid_ok; ++a) {
            for (uint32_t b = 0u; b < n && resid_ok; ++b) {
                // Modus ponens: `a ^ (a => b) <= b`
                if (!le(meet_t[a][impl_t[a][b]], b)) resid_ok = false;
                for (uint32_t c = 0u; c < n; ++c) {
                    if (le(meet_t[c][a], b) != le(c, impl_t[a][b])) {
                        resid_ok = false; break;
                    }
                }
            }
        }

        bool dni_ok = true;      // `a <= ~~a`
        bool brouwer3_ok = true; // `~~~a == ~a`
        bool glivenko_ok = true; // `~~(a v ~a) == top`
        bool em_all = true;      // `a v ~a == top`
        bool dne_all = true;     // `~~a == a`
        uint32_t em_fails = 0u;

        for (uint32_t a = 0u; a < n; ++a) {
            uint32_t na = neg_t[a];
            uint32_t nna = neg_t[na];
            uint32_t nnna = neg_t[nna];
            uint32_t avna = join_t[a][na];
            if (!le(a, nna)) dni_ok = false;
            if (nnna != na) brouwer3_ok = false;
            if (neg_t[neg_t[avna]] != top) glivenko_ok = false;
            if (avna != top) { em_all = false; ++em_fails; }
            if (nna != a) dne_all = false;
        }

        bool int_ok = resid_ok && dni_ok && brouwer3_ok && glivenko_ok;
        bool sqf_ok = (in.family_kind != 1u) || ((em_all ? 1u : 0u) == in.is_squarefree_N);

        W16aHeytingOut ro = {};
        ro.intuitionistic_laws_ok  = int_ok ? 1u : 0u;
        ro.excluded_middle_holds   = em_all ? 1u : 0u;
        ro.double_neg_elim_holds   = dne_all ? 1u : 0u;
        ro.em_iff_dne_ok           = (em_all == dne_all) ? 1u : 0u;
        ro.divisor_sqfree_match_ok = sqf_ok ? 1u : 0u;
        ro.glivenko_holds          = glivenko_ok ? 1u : 0u;
        ro.bivalence_failures      = em_fails;
        p.out[gid] = ro;
    }
}

// ===========================================================================
// Kernel 16B: Ackermann-Peter Growth Hierarchy, Universal Diagonalization
// (`512` 32x32 Evaluator Tables) & Categorical Galois Connections / Adjoint
// Functors (`L -| R`, Lawvere Quantifiers `Exists_f -| f^* -| Forall_f`,
// and `Free -| Forget` Hom-Bijections)!
// ===========================================================================
struct W16bDiagAdjIn {
    uint32_t eval_tbl[32 * 32]; // Total evaluator candidate `E(prog_e, input_x)` on `0..31`
    uint8_t  fn_map[8];         // Set map `f : {0..7} -> {0..7}` for Lawvere `Exists_f -| f^* -| Forall_f`!
    uint32_t monoid_sz;         // `|M|` for `Free(S) -| Forget(M)` check (`|Hom_Mon(Free(S), M)| == |M|^|S|`)
    uint32_t gen_sz;            // `|S|`
};
static_assert(sizeof(W16bDiagAdjIn) == 4112, "W16bDiagAdjIn must be 4112 bytes");

struct W16bDiagAdjOut {
    uint32_t diagonal_escapes_all_ok; // `1` iff `g(x) = E(x, x) + 1` differs from `E(e, -)` at `x = e` for all `e = 0..31`!
    uint32_t lawvere_exists_adj_ok;   // `Exists_f(A) subseteq B  <=>  A subseteq f^{-1}(B)` across `256 x 256` pairs!
    uint32_t lawvere_forall_adj_ok;   // `f^{-1}(B) subseteq A   <=>  B subseteq Forall_f(A)` across `256 x 256` pairs!
    uint32_t triangle_identities_ok;  // Unit-counit zig-zag identities `f^* Exists_f f^* == f^*` & `Exists_f f^* Exists_f == Exists_f`!
    uint64_t free_forget_hom_count;   // `|M|^{|S|}`
    uint64_t ack_3_8;                 // `A(3, 8) == 2045` (computed on thread 0)
    uint64_t ack_4_1;                 // `A(4, 1) == 65533` (computed on thread 0)
    uint64_t pad;
};
static_assert(sizeof(W16bDiagAdjOut) == 48, "W16bDiagAdjOut must be 48 bytes");

struct ParamsW16b {
    const W16bDiagAdjIn* items;
    W16bDiagAdjOut*      out;
    uint32_t             n_items;
    uint32_t             pad;
};

KERNEL void k_w16b_ackermann_halting_adjunction(ParamsW16b p) {
#if defined(BB_HOST_MAIN)
    for (uint32_t gid = 0u; gid < p.n_items; ++gid) {
#else
    uint32_t gid = (uint32_t)BB_GID();
    if (gid < p.n_items) {
#endif
        const W16bDiagAdjIn in = p.items[gid];

        // 1. Universal Diagonalization Escape (`g(x) = E(x, x) + 1` differs from `E(e, -)` for ALL `e = 0..31`!)
        bool diag_ok = true;
        for (uint32_t e = 0u; e < 32u; ++e) {
            uint32_t g_e = in.eval_tbl[e * 32u + e] + 1u;
            if (in.eval_tbl[e * 32u + e] == g_e) { diag_ok = false; break; }
        }

        // 2. Lawvere's Categorical Quantifier Adjunction `Exists_f -| f^* -| Forall_f` on `P({0..7})` (`256` subsets!):
        //    For `f : {0..7} -> {0..7}`:
        //      - `pullback f^*(B)   = { x : f(x) in B }`
        //      - `exists_f(A)       = { y : exists x in A, f(x) == y }` (direct image)
        //      - `forall_f(A)       = { y : forall x, f(x) == y -> x in A }` (universal image)
        uint8_t pull_t[256], ex_t[256], all_t[256];
        for (uint32_t S = 0u; S < 256u; ++S) {
            uint8_t pb = 0u, ex = 0u, al = 0xFFu;
            for (uint32_t x = 0u; x < 8u; ++x) {
                uint8_t fx = in.fn_map[x] & 7u;
                if ((S >> fx) & 1u) pb |= (uint8_t)(1u << x);
                if ((S >> x) & 1u)  ex |= (uint8_t)(1u << fx);
                else                al &= (uint8_t)~(1u << fx);
            }
            pull_t[S] = pb;
            ex_t[S]   = ex;
            all_t[S]  = al;
        }

        bool ex_adj_ok = true;
        bool al_adj_ok = true;
        bool tri_ok = true;
        for (uint32_t A = 0u; A < 256u; ++A) {
            // Triangle zig-zag identities: `ex(pull(ex(A))) == ex(A)` & `pull(ex(pull(A))) == pull(A)` & `all(pull(all(A))) == all(A)`!
            if (ex_t[pull_t[ex_t[A]]] != ex_t[A]) tri_ok = false;
            if (pull_t[ex_t[pull_t[A]]] != pull_t[A]) tri_ok = false;
            if (all_t[pull_t[all_t[A]]] != all_t[A]) tri_ok = false;

            for (uint32_t B = 0u; B < 256u; ++B) {
                bool lhs_ex = ((ex_t[A] & B) == ex_t[A]);
                bool rhs_ex = ((A & pull_t[B]) == A);
                if (lhs_ex != rhs_ex) ex_adj_ok = false;

                bool lhs_al = ((pull_t[B] & A) == pull_t[B]);
                bool rhs_al = ((B & all_t[A]) == B);
                if (lhs_al != rhs_al) al_adj_ok = false;
            }
        }

        // 3. Free -| Forget Hom-set cardinality `|Hom_Mon(Free(S), M)| == |M|^|S|`
        uint64_t hom_cnt = 1ULL;
        for (uint32_t i = 0u; i < in.gen_sz; ++i) hom_cnt *= (uint64_t)in.monoid_sz;

        W16bDiagAdjOut ro = {};
        ro.diagonal_escapes_all_ok = diag_ok ? 1u : 0u;
        ro.lawvere_exists_adj_ok   = ex_adj_ok ? 1u : 0u;
        ro.lawvere_forall_adj_ok   = al_adj_ok ? 1u : 0u;
        ro.triangle_identities_ok  = tri_ok ? 1u : 0u;
        ro.free_forget_hom_count   = hom_cnt;

        if (gid == 0u) {
            // Stack depth for `A(3, 8)` and `A(4, 1)` when `m <= 2` is closed:
            // `A(3, n)` pushes `(2)` + `(3, n-1)` -> max stack depth `<= 16` (`st_m[64]` suffices!!)!
            uint32_t st_small[64];
            auto run_ack = [&](uint32_t m0, uint64_t n0) -> uint64_t {
                uint32_t sp = 0u;
                st_small[sp++] = m0;
                uint64_t n = n0;
                while (sp > 0u) {
                    uint32_t m = st_small[--sp];
                    if (m == 0u) n += 1ULL;
                    else if (m == 1u) n += 2ULL;
                    else if (m == 2u) {
                        uint64_t acc = 3ULL;
                        for (uint64_t k = 0ULL; k < n; ++k) acc += 2ULL;
                        n = acc;
                    } else if (n == 0ULL) {
                        st_small[sp++] = m - 1u;
                        n = 1ULL;
                    } else {
                        st_small[sp++] = m - 1u;
                        st_small[sp++] = m;
                        n -= 1ULL;
                    }
                }
                return n;
            };
            ro.ack_3_8 = run_ack(3u, 8ULL); // 2^(8+3) - 3 = 2045
            ro.ack_4_1 = run_ack(4u, 1ULL); // 2^16 - 3 = 65533
        }
        p.out[gid] = ro;
    }
}

#if defined(BB_HOST_MAIN)
static bool read_vec(const char* path, void* dst, size_t bytes) {
    FILE* f = std::fopen(path, "rb");
    if (!f) return false;
    size_t got = std::fread(dst, 1, bytes, f);
    std::fclose(f);
    return got == bytes;
}

static bool write_vec(const char* path, const void* src, size_t bytes) {
    FILE* f = std::fopen(path, "wb");
    if (!f) return false;
    size_t put = std::fwrite(src, 1, bytes, f);
    std::fclose(f);
    return put == bytes;
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    int mode = std::atoi(argv[1]);
    if (mode == 1) {
        if (argc < 5) return 2;
        uint32_t n = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<W16aHeytingIn> in_v(n);
        std::vector<W16aHeytingOut> out_v(n);
        if (!read_vec(argv[3], in_v.data(), n * sizeof(W16aHeytingIn))) return 3;
        k_w16a_heyting_vs_boolean(ParamsW16a{in_v.data(), out_v.data(), n, 0u});
        return write_vec(argv[4], out_v.data(), n * sizeof(W16aHeytingOut)) ? 0 : 4;
    }
    if (mode == 2) {
        if (argc < 5) return 2;
        uint32_t n = (uint32_t)std::strtoul(argv[2], nullptr, 10);
        std::vector<W16bDiagAdjIn> in_v(n);
        std::vector<W16bDiagAdjOut> out_v(n);
        if (!read_vec(argv[3], in_v.data(), n * sizeof(W16bDiagAdjIn))) return 3;
        k_w16b_ackermann_halting_adjunction(ParamsW16b{in_v.data(), out_v.data(), n, 0u});
        return write_vec(argv[4], out_v.data(), n * sizeof(W16bDiagAdjOut)) ? 0 : 4;
    }
    return 2;
}
#endif
