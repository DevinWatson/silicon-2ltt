// ============================================================================
// Pure-Integer Exact N=7 (1,044 graphs, 39 PSD blocks) Flag Algebra Table Builder
//   Computes canonical unlabeled graphs G_7, all types tau (t in {1, 3, 5}),
//   all k-vertex flags (2k - t = 7 => k in {4, 5, 6}), and exact integer sparse
//   multiplication tensors P_{tau, g}[a, b] with exact common denominator per block!
//   Also supports N=6 and N=5 for exact cross-verification against Python.
//   ZERO floating-point types or operations!
// ============================================================================

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_N 7
#define MAX_GRAPHS 1200
#define MAX_TYPES 64
#define MAX_FLAGS 128

static void mask_to_adj(int n, uint32_t mask, uint8_t adj[MAX_N]) {
    memset(adj, 0, MAX_N);
    int bit = 0;
    for (int v = 0; v < n; ++v) {
        for (int u = 0; u < v; ++u) {
            if ((mask >> bit) & 1u) {
                adj[u] |= (uint8_t)(1u << v);
                adj[v] |= (uint8_t)(1u << u);
            }
            ++bit;
        }
    }
}

static inline uint32_t extract_induced(const uint8_t adj[MAX_N], const int *verts, int m) {
    uint32_t out = 0;
    int bit = 0;
    for (int b = 0; b < m; ++b) {
        uint8_t ab = adj[verts[b]];
        for (int a = 0; a < b; ++a) {
            if ((ab >> verts[a]) & 1u) out |= (1u << bit);
            ++bit;
        }
    }
    return out;
}

// Fast exact flag canonicalizer: fixes labeled vertices 0..t-1, permutes t..k-1
static uint32_t canon_flag(int k, int t, uint32_t mask) {
    int s = k - t;
    if (s <= 1) return mask;
    uint8_t adj[MAX_N];
    mask_to_adj(k, mask, adj);
    if (s == 2) {
        // Only 2 permutations of (t, t+1): identity and swap
        int p[MAX_N];
        for (int i = 0; i < k; ++i) p[i] = i;
        p[t] = t + 1; p[t + 1] = t;
        uint32_t m2 = extract_induced(adj, p, k);
        return (m2 < mask) ? m2 : mask;
    }
    // s == 3 (6 permutations of t..t+2)
    static const int P3[6][3] = {
        {0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}
    };
    uint32_t best = mask;
    int p[MAX_N];
    for (int i = 0; i < t; ++i) p[i] = i;
    for (int pi = 1; pi < 6; ++pi) {
        for (int j = 0; j < 3; ++j) p[t + j] = t + P3[pi][j];
        uint32_t m2 = extract_induced(adj, p, k);
        if (m2 < best) best = m2;
    }
    return best;
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a;
    uint32_t y = *(const uint32_t *)b;
    return (x < y) ? -1 : (x > y ? 1 : 0);
}

// Enumerate all unlabeled canonical graphs on n <= 7 vertices via bitset orbit marking!
static int enumerate_graphs(int n, uint32_t *out_graphs) {
    int num_e = (n * (n - 1)) / 2;
    uint32_t total = 1u << num_e;
    uint8_t *seen = (uint8_t *)calloc((total + 7u) >> 3, 1);
    if (!seen) { fprintf(stderr, "OOM seen\n"); exit(1); }

    // Precompute all n! permutations
    int fact = 1;
    for (int i = 2; i <= n; ++i) fact *= i;
    int (*perms)[MAX_N] = (int (*)[MAX_N])malloc((size_t)fact * sizeof(*perms));
    int p[MAX_N];
    for (int i = 0; i < n; ++i) p[i] = i;
    int pidx = 0;
    // Next permutation loop
    while (1) {
        memcpy(perms[pidx++], p, sizeof(p));
        int i = n - 2;
        while (i >= 0 && p[i] >= p[i + 1]) --i;
        if (i < 0) break;
        int j = n - 1;
        while (p[j] <= p[i]) --j;
        int tmp = p[i]; p[i] = p[j]; p[j] = tmp;
        for (int l = i + 1, r = n - 1; l < r; ++l, --r) {
            tmp = p[l]; p[l] = p[r]; p[r] = tmp;
        }
    }

    int count = 0;
    uint8_t adj[MAX_N];
    for (uint32_t m = 0; m < total; ++m) {
        if ((seen[m >> 3] >> (m & 7u)) & 1u) continue;
        // Mark entire orbit of m; m itself is minimum because we iterate m ascending!
        out_graphs[count++] = m;
        mask_to_adj(n, m, adj);
        for (int pi = 0; pi < fact; ++pi) {
            uint32_t pm = extract_induced(adj, perms[pi], n);
            seen[pm >> 3] |= (uint8_t)(1u << (pm & 7u));
        }
    }
    free(perms);
    free(seen);
    return count;
}

static int find_u32_sorted(const uint32_t *arr, int n, uint32_t val) {
    int lo = 0, hi = n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        if (arr[mid] == val) return mid;
        if (arr[mid] < val) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}

// Sparse entry buffer
typedef struct {
    uint16_t a;
    uint16_t b;
    uint32_t val;
} SparseEntry;

static uint32_t factorial_u32(int n) {
    uint32_t r = 1;
    for (int i = 2; i <= n; ++i) r *= (uint32_t)i;
    return r;
}

// Recursively enumerate all ordered t-tuples T of {0..N-1}
static int g_N;
static uint8_t g_adjs[MAX_GRAPHS][MAX_N];
static int g_num_g;

// For a given (t, k), process ALL types tau simultaneously in ONE pass over all ordered T!
typedef struct {
    int t;
    int k;
    int s;
    int num_types;
    uint32_t type_masks[MAX_TYPES];
    int flag_counts[MAX_TYPES];
    uint32_t flags[MAX_TYPES][MAX_FLAGS];
    uint32_t denom;
    // For each type, dense mat[num_g][m*m]
    uint32_t *mats[MAX_TYPES];
} TKLevel;

// Fast table mapping raw 2^(num_ek) flag mask (for a given type) -> flag_id!
// For t=5,k=6: free_e = 5 -> 32 entries. For t=3,k=5: free_e = 7 -> 128 entries. For t=1,k=4: free_e = 6 -> 64 entries!
static int g_ext_to_fid[MAX_TYPES][128];

static void process_graph_tk(int g_idx, TKLevel *lvl) {
    const uint8_t *adj = g_adjs[g_idx];
    int N = g_N;
    int t = lvl->t;
    int s = lvl->s;
    int num_et = (t * (t - 1)) / 2;
    int num_types = lvl->num_types;

    // Generate all ordered t-tuples T using simple nested loops depending on t (t in {1, 2, 3, 4, 5})
    // Wait: we can do a clean iterative/recursive helper over all ordered t-tuples!
    // Even faster: pre-enumerate all ordered (T[0..t-1], A[0..s-1], B[0..s-1])?
    // Wait: N <= 7, so doing recursive T + combinations A is super fast!
    int T[MAX_N];
    int used[MAX_N] = {0};

    // Helper for fixed T (already matched tau_id): iterate all combinations A of size s from rem[0..2s-1]
    // Since s in {1, 2, 3}:
    //   s == 1: rem has 2 elems -> 2 choices: (rem[0], rem[1]) and (rem[1], rem[0])
    //   s == 2: rem has 4 elems -> C(4,2) = 6 choices
    //   s == 3: rem has 6 elems -> C(6,3) = 20 choices
    static const int C2[2][2] = {{0,1},{1,0}};
    static const int C4[6][4] = {
        {0,1,2,3},{0,2,1,3},{0,3,1,2},{1,2,0,3},{1,3,0,2},{2,3,0,1}
    };
    static const int C6[20][6] = {
        {0,1,2,3,4,5},{0,1,3,2,4,5},{0,1,4,2,3,5},{0,1,5,2,3,4},
        {0,2,3,1,4,5},{0,2,4,1,3,5},{0,2,5,1,3,4},{0,3,4,1,2,5},
        {0,3,5,1,2,4},{0,4,5,1,2,3},{1,2,3,0,4,5},{1,2,4,0,3,5},
        {1,2,5,0,3,4},{1,3,4,0,2,5},{1,3,5,0,2,4},{1,4,5,0,2,3},
        {2,3,4,0,1,5},{2,3,5,0,1,4},{2,4,5,0,1,3},{3,4,5,0,1,2}
    };

    // Build all ordered t-tuples via stackless odometer or simple recursion?
    // Let's write explicit clean stack recursion with depth <= 5:
    int stack_v[MAX_N];
    int depth = 0;
    stack_v[0] = 0;
    while (depth >= 0) {
        if (depth == t) {
            uint32_t tmask = extract_induced(adj, T, t);
            int tid = find_u32_sorted(lvl->type_masks, num_types, tmask);
            if (tid >= 0) {
                int rem[MAX_N], rc = 0;
                for (int v = 0; v < N; ++v) if (!used[v]) rem[rc++] = v;
                int m = lvl->flag_counts[tid];
                uint32_t *mat = lvl->mats[tid] + (size_t)g_idx * (size_t)(m * m);
                const int *ext_map = g_ext_to_fid[tid];
                int vertsA[MAX_N], vertsB[MAX_N];
                for (int i = 0; i < t; ++i) { vertsA[i] = T[i]; vertsB[i] = T[i]; }
                int k = lvl->k;
                if (s == 1) {
                    for (int ci = 0; ci < 2; ++ci) {
                        vertsA[t] = rem[C2[ci][0]];
                        vertsB[t] = rem[C2[ci][1]];
                        uint32_t extA = extract_induced(adj, vertsA, k) >> num_et;
                        uint32_t extB = extract_induced(adj, vertsB, k) >> num_et;
                        int fa = ext_map[extA];
                        int fb = ext_map[extB];
                        mat[fa * m + fb] += 1u;
                    }
                } else if (s == 2) {
                    for (int ci = 0; ci < 6; ++ci) {
                        vertsA[t] = rem[C4[ci][0]]; vertsA[t+1] = rem[C4[ci][1]];
                        vertsB[t] = rem[C4[ci][2]]; vertsB[t+1] = rem[C4[ci][3]];
                        uint32_t extA = extract_induced(adj, vertsA, k) >> num_et;
                        uint32_t extB = extract_induced(adj, vertsB, k) >> num_et;
                        int fa = ext_map[extA];
                        int fb = ext_map[extB];
                        mat[fa * m + fb] += 1u;
                    }
                } else if (s == 3) {
                    for (int ci = 0; ci < 20; ++ci) {
                        vertsA[t] = rem[C6[ci][0]]; vertsA[t+1] = rem[C6[ci][1]]; vertsA[t+2] = rem[C6[ci][2]];
                        vertsB[t] = rem[C6[ci][3]]; vertsB[t+1] = rem[C6[ci][4]]; vertsB[t+2] = rem[C6[ci][5]];
                        uint32_t extA = extract_induced(adj, vertsA, k) >> num_et;
                        uint32_t extB = extract_induced(adj, vertsB, k) >> num_et;
                        int fa = ext_map[extA];
                        int fb = ext_map[extB];
                        mat[fa * m + fb] += 1u;
                    }
                }
            }
            depth--;
            if (depth >= 0) {
                used[T[depth]] = 0;
                stack_v[depth]++;
            }
            continue;
        }
        int v = stack_v[depth];
        while (v < N && used[v]) ++v;
        if (v == N) {
            depth--;
            if (depth >= 0) {
                used[T[depth]] = 0;
                stack_v[depth]++;
            }
        } else {
            T[depth] = v;
            used[v] = 1;
            stack_v[depth] = v;
            depth++;
            if (depth < t) stack_v[depth] = 0;
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <N in 5..7> <out_bin_path>\n", argv[0]);
        return 1;
    }
    int N = atoi(argv[1]);
    if (N < 4 || N > 7) {
        fprintf(stderr, "N must be in 4..7\n");
        return 1;
    }
    const char *out_path = argv[2];
    g_N = N;

    uint32_t graphs[MAX_GRAPHS];
    g_num_g = enumerate_graphs(N, graphs);
    for (int g = 0; g < g_num_g; ++g) {
        mask_to_adj(N, graphs[g], g_adjs[g]);
    }

    // Collect valid (t, k) levels
    TKLevel levels[4];
    int num_levels = 0;
    int total_blocks = 0;
    for (int t = 1; t < N; ++t) {
        if (((N + t) & 1) != 0) continue;
        int k = (N + t) / 2;
        if (!(t < k && k < N)) continue;
        TKLevel *lvl = &levels[num_levels++];
        memset(lvl, 0, sizeof(*lvl));
        lvl->t = t;
        lvl->k = k;
        lvl->s = k - t;
        lvl->denom = factorial_u32(N) / (factorial_u32(lvl->s) * factorial_u32(lvl->s));
        lvl->num_types = enumerate_graphs(t, lvl->type_masks);
        total_blocks += lvl->num_types;

        int num_et = (t * (t - 1)) / 2;
        int num_ek = (k * (k - 1)) / 2;
        int free_e = num_ek - num_et;
        uint32_t n_ext = 1u << free_e;

        for (int ti = 0; ti < lvl->num_types; ++ti) {
            uint32_t tm = lvl->type_masks[ti];
            uint32_t tmp_flags[128];
            int fc = 0;
            for (uint32_t ext = 0; ext < n_ext; ++ext) {
                uint32_t fm = canon_flag(k, t, tm | (ext << num_et));
                int found = 0;
                for (int q = 0; q < fc; ++q) if (tmp_flags[q] == fm) { found = 1; break; }
                if (!found) tmp_flags[fc++] = fm;
            }
            qsort(tmp_flags, (size_t)fc, sizeof(uint32_t), cmp_u32);
            lvl->flag_counts[ti] = fc;
            memcpy(lvl->flags[ti], tmp_flags, (size_t)fc * sizeof(uint32_t));
            lvl->mats[ti] = (uint32_t *)calloc((size_t)g_num_g * (size_t)(fc * fc), sizeof(uint32_t));
            if (!lvl->mats[ti]) { fprintf(stderr, "OOM mats\n"); return 1; }
        }
    }

    // Populate all matrices
    for (int li = 0; li < num_levels; ++li) {
        TKLevel *lvl = &levels[li];
        int num_et = (lvl->t * (lvl->t - 1)) / 2;
        int num_ek = (lvl->k * (lvl->k - 1)) / 2;
        uint32_t n_ext = 1u << (num_ek - num_et);
        for (int ti = 0; ti < lvl->num_types; ++ti) {
            uint32_t tm = lvl->type_masks[ti];
            for (uint32_t ext = 0; ext < n_ext; ++ext) {
                uint32_t fm = canon_flag(lvl->k, lvl->t, tm | (ext << num_et));
                g_ext_to_fid[ti][ext] = find_u32_sorted(lvl->flags[ti], lvl->flag_counts[ti], fm);
            }
        }
        for (int g = 0; g < g_num_g; ++g) {
            process_graph_tk(g, lvl);
        }
    }

    // Write compact binary file:
    //   magic u64 = 0x464C414754424C37 ("FLAGTBL7")
    //   N u32, num_g u32, total_blocks u32
    //   graphs[num_g] u32
    //   for each block:
    //     t u32, k u32, tau_mask u32, m u32, denom u32, nnz_total u32
    //     for each g in 0..num_g-1:
    //       nnz_g u32
    //       nnz_g entries of (uint16_t a, uint16_t b, uint32_t val) (symmetric upper+lower, exact!)
    FILE *fp = fopen(out_path, "wb");
    if (!fp) { perror("fopen"); return 1; }
    uint64_t magic = 0x464C414754424C37ULL;
    uint32_t hdr[3] = {(uint32_t)N, (uint32_t)g_num_g, (uint32_t)total_blocks};
    fwrite(&magic, 8, 1, fp);
    fwrite(hdr, 4, 3, fp);
    fwrite(graphs, 4, (size_t)g_num_g, fp);

    uint64_t grand_nnz = 0;
    for (int li = 0; li < num_levels; ++li) {
        TKLevel *lvl = &levels[li];
        for (int ti = 0; ti < lvl->num_types; ++ti) {
            int m = lvl->flag_counts[ti];
            uint32_t *allm = lvl->mats[ti];
            // Verify symmetry & count nnz
            uint32_t blk_nnz = 0;
            for (int g = 0; g < g_num_g; ++g) {
                uint32_t *mat = allm + (size_t)g * (size_t)(m * m);
                for (int a = 0; a < m; ++a) {
                    for (int b = 0; b < m; ++b) {
                        if (mat[a * m + b] != mat[b * m + a]) {
                            fprintf(stderr, "ASYMMETRY BUG t=%d ti=%d g=%d (%d,%d)\n", lvl->t, ti, g, a, b);
                            return 2;
                        }
                        if (mat[a * m + b] != 0u) ++blk_nnz;
                    }
                }
            }
            uint32_t bhdr[6] = {
                (uint32_t)lvl->t, (uint32_t)lvl->k, lvl->type_masks[ti],
                (uint32_t)m, lvl->denom, blk_nnz
            };
            fwrite(bhdr, 4, 6, fp);
            SparseEntry *ebuf = (SparseEntry *)malloc((size_t)(m * m) * sizeof(SparseEntry));
            for (int g = 0; g < g_num_g; ++g) {
                uint32_t *mat = allm + (size_t)g * (size_t)(m * m);
                uint32_t cnt = 0;
                for (int a = 0; a < m; ++a) {
                    for (int b = 0; b < m; ++b) {
                        uint32_t v = mat[a * m + b];
                        if (v != 0u) {
                            ebuf[cnt].a = (uint16_t)a;
                            ebuf[cnt].b = (uint16_t)b;
                            ebuf[cnt].val = v;
                            ++cnt;
                        }
                    }
                }
                fwrite(&cnt, 4, 1, fp);
                if (cnt > 0) fwrite(ebuf, sizeof(SparseEntry), cnt, fp);
            }
            free(ebuf);
            free(allm);
            grand_nnz += blk_nnz;
        }
    }
    fclose(fp);
    printf("BUILT N=%d |G_N|=%d blocks=%d grand_nnz=%llu -> %s\n",
           N, g_num_g, total_blocks, (unsigned long long)grand_nnz, out_path);
    return 0;
}
