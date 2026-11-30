/* Pass-3 Track 1B: Exact C99 N=7 Tournament Flag Algebra Table Generator (`456` tournaments, `15` PSD blocks).
 *
 * Emits the exact same `0x464C414754424C37` binary format as `nt_flag7_tables.c` so our
 * Primal Clarabel SDP solver AND our zero-trust `SilVM-0` `FLAGQAC2` dual-CCX certifier
 * (`C99 == Rust: OK`) work completely unchanged on ALL 4 4-vertex AND ALL 12 5-vertex tournaments!
 *
 * Tournament bit encoding on `n` vertices (0 <= u < v < n):
 *   bit `(v*(v-1))/2 + u` is 1 iff directed edge `u -> v`, 0 iff `v -> u`.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_N 7
#define MAX_G 512
#define MAX_F 256

static inline uint32_t pair_bit(int u, int v) {
    return (uint32_t)((v * (v - 1)) / 2 + u);
}

static void mask_to_out(int n, uint32_t mask, uint8_t out[MAX_N]) {
    for (int i = 0; i < n; ++i) out[i] = 0;
    int bit = 0;
    for (int v = 0; v < n; ++v) {
        for (int u = 0; u < v; ++u) {
            if ((mask >> bit) & 1u) out[u] |= (uint8_t)(1u << v);
            else out[v] |= (uint8_t)(1u << u);
            ++bit;
        }
    }
}

static uint32_t extract_sub(const uint8_t out[MAX_N], const int *verts, int m) {
    uint32_t mask = 0;
    int bit = 0;
    for (int b = 0; b < m; ++b) {
        int vb = verts[b];
        for (int a = 0; a < b; ++a) {
            if ((out[verts[a]] >> vb) & 1u) mask |= (1u << bit);
            ++bit;
        }
    }
    return mask;
}

static int next_perm(int *p, int n) {
    int i = n - 2;
    while (i >= 0 && p[i] >= p[i + 1]) --i;
    if (i < 0) return 0;
    int j = n - 1;
    while (p[j] <= p[i]) --j;
    int t = p[i]; p[i] = p[j]; p[j] = t;
    for (int l = i + 1, r = n - 1; l < r; ++l, --r) {
        t = p[l]; p[l] = p[r]; p[r] = t;
    }
    return 1;
}

/* Canonical unlabeled tournament on `n` vertices (minimum mask over all n! perms,
 * accelerated by out-degree sorting prune!). */
static uint32_t canon_tourn(int n, uint32_t mask) {
    uint8_t out[MAX_N];
    mask_to_out(n, mask, out);
    int p[MAX_N];
    for (int i = 0; i < n; ++i) p[i] = i;
    uint32_t best = 0xFFFFFFFFu;
    do {
        uint32_t m = 0;
        int bit = 0;
        for (int b = 0; b < n; ++b) {
            int pb = p[b];
            for (int a = 0; a < b; ++a) {
                if ((out[p[a]] >> pb) & 1u) m |= (1u << bit);
                ++bit;
            }
        }
        if (m < best) best = m;
    } while (next_perm(p, n));
    return best;
}

/* Canonical labeled `k`-flag with first `t` vertices fixed (0..t-1), permuting only `t..k-1`. */
static uint32_t canon_flag(int k, int t, uint32_t mask) {
    uint8_t out[MAX_N];
    mask_to_out(k, mask, out);
    int p[MAX_N];
    for (int i = 0; i < k; ++i) p[i] = i;
    uint32_t best = 0xFFFFFFFFu;
    int r = k - t;
    if (r <= 1) return mask;
    do {
        uint32_t m = 0;
        int bit = 0;
        for (int b = 0; b < k; ++b) {
            int pb = p[b];
            for (int a = 0; a < b; ++a) {
                if ((out[p[a]] >> pb) & 1u) m |= (1u << bit);
                ++bit;
            }
        }
        if (m < best) best = m;
    } while (next_perm(p + t, r));
    return best;
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static int bsearch_u32(const uint32_t *arr, int n, uint32_t val) {
    int lo = 0, hi = n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        if (arr[mid] == val) return mid;
        if (arr[mid] < val) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}

static int enum_unlabeled_tournaments(int n, uint32_t *out_arr) {
    int edges = (n * (n - 1)) / 2;
    uint32_t total = 1u << edges;
    /* Use simple hash/mark or sort+dedup for n <= 6; for n=7 use extension from n=6! */
    if (n <= 5) {
        uint32_t *tmp = (uint32_t *)malloc((size_t)total * sizeof(uint32_t));
        for (uint32_t m = 0; m < total; ++m) tmp[m] = canon_tourn(n, m);
        qsort(tmp, total, sizeof(uint32_t), cmp_u32);
        int cnt = 0;
        for (uint32_t i = 0; i < total; ++i) {
            if (i == 0 || tmp[i] != tmp[i - 1]) out_arr[cnt++] = tmp[i];
        }
        free(tmp);
        return cnt;
    }
    /* Inductive extension: every canonical n-tournament is obtained by adding 1 vertex to some (n-1)-tournament! */
    uint32_t prev[512];
    int n_prev = enum_unlabeled_tournaments(n - 1, prev);
    int n_ext = 1 << (n - 1);
    uint32_t *tmp = (uint32_t *)malloc((size_t)(n_prev * n_ext) * sizeof(uint32_t));
    int idx = 0;
    int base_edges = ((n - 1) * (n - 2)) / 2;
    for (int i = 0; i < n_prev; ++i) {
        uint32_t pm = prev[i];
        for (int ext = 0; ext < n_ext; ++ext) {
            uint32_t nm = pm | ((uint32_t)ext << base_edges);
            tmp[idx++] = canon_tourn(n, nm);
        }
    }
    qsort(tmp, (size_t)idx, sizeof(uint32_t), cmp_u32);
    int cnt = 0;
    for (int i = 0; i < idx; ++i) {
        if (i == 0 || tmp[i] != tmp[i - 1]) out_arr[cnt++] = tmp[i];
    }
    free(tmp);
    return cnt;
}

static int enum_flags_for_type(int k, int t, uint32_t tau_mask, uint32_t *out_flags) {
    int tau_edges = (t * (t - 1)) / 2;
    int tot_edges = (k * (k - 1)) / 2;
    int free_edges = tot_edges - tau_edges;
    uint32_t total = 1u << free_edges;
    uint32_t *tmp = (uint32_t *)malloc((size_t)total * sizeof(uint32_t));
    for (uint32_t fe = 0; fe < total; ++fe) {
        uint32_t fm = tau_mask | (fe << tau_edges);
        tmp[fe] = canon_flag(k, t, fm);
    }
    qsort(tmp, total, sizeof(uint32_t), cmp_u32);
    int cnt = 0;
    for (uint32_t i = 0; i < total; ++i) {
        if (i == 0 || tmp[i] != tmp[i - 1]) out_flags[cnt++] = tmp[i];
    }
    free(tmp);
    return cnt;
}

typedef struct {
    uint16_t a;
    uint16_t b;
    uint32_t v;
} SpEntry;

static uint32_t falling_fact(int n, int r) {
    uint32_t res = 1;
    for (int i = 0; i < r; ++i) res *= (uint32_t)(n - i);
    return res;
}

static uint32_t nCr(int n, int r) {
    if (r < 0 || r > n) return 0;
    uint32_t num = 1, den = 1;
    for (int i = 0; i < r; ++i) {
        num *= (uint32_t)(n - i);
        den *= (uint32_t)(i + 1);
    }
    return num / den;
}

/* Recursively enumerate all ordered injections theta: [t] -> [N] whose induced tournament == tau_mask */
typedef struct {
    int N, t, k, m_flags;
    uint32_t tau_mask;
    const uint8_t *g_out;
    const uint32_t *flags;
    uint32_t *mat; /* m_flags * m_flags */
} ProdCtx;

static void accum_disjoint_pairs(ProdCtx *ctx, const int *theta, const int *rem, int n_rem) {
    int r = ctx->k - ctx->t;
    int va[MAX_N], vb[MAX_N];
    for (int i = 0; i < ctx->t; ++i) { va[i] = theta[i]; vb[i] = theta[i]; }
    /* Choose r-subset A of rem[0..n_rem-1], then B = complement in rem (since n_rem = 2*r for 2k - t = N!) */
    int total_masks = 1 << n_rem;
    for (int am = 0; am < total_masks; ++am) {
        if (__builtin_popcount((unsigned)am) != r) continue;
        int ia = ctx->t, ib = ctx->t;
        for (int i = 0; i < n_rem; ++i) {
            if ((am >> i) & 1) va[ia++] = rem[i];
            else vb[ib++] = rem[i];
        }
        uint32_t fa = canon_flag(ctx->k, ctx->t, extract_sub(ctx->g_out, va, ctx->k));
        uint32_t fb = canon_flag(ctx->k, ctx->t, extract_sub(ctx->g_out, vb, ctx->k));
        int id_a = bsearch_u32(ctx->flags, ctx->m_flags, fa);
        int id_b = bsearch_u32(ctx->flags, ctx->m_flags, fb);
        ctx->mat[id_a * ctx->m_flags + id_b] += 1u;
    }
}

static void dfs_theta(ProdCtx *ctx, int depth, int used_mask, int *theta) {
    if (depth >= ctx->t) {
        int rem[MAX_N], nr = 0;
        for (int v = 0; v < ctx->N; ++v) {
            if (!((used_mask >> v) & 1)) rem[nr++] = v;
        }
        accum_disjoint_pairs(ctx, theta, rem, nr);
        return;
    }
    for (int v = 0; v < ctx->N; ++v) {
        if ((used_mask >> v) & 1) continue;
        /* Prune immediately if edge from theta[0..depth-1] to v disagrees with tau_mask! */
        int ok = 1;
        for (int a = 0; a < depth; ++a) {
            uint32_t want = (ctx->tau_mask >> pair_bit(a, depth)) & 1u;
            uint32_t have = (ctx->g_out[theta[a]] >> v) & 1u;
            if (want != have) { ok = 0; break; }
        }
        if (!ok) continue;
        theta[depth] = v;
        dfs_theta(ctx, depth + 1, used_mask | (1 << v), theta);
    }
}

int main(int argc, char **argv) {
    int N = (argc >= 2) ? atoi(argv[1]) : 7;
    const char *out_path = (argc >= 3) ? argv[2] : "tourn_tables_N7.bin";
    clock_t t0 = clock();

    uint32_t graphs[MAX_G];
    int num_g = enum_unlabeled_tournaments(N, graphs);
    uint8_t g_outs[MAX_G][MAX_N];
    for (int g = 0; g < num_g; ++g) mask_to_out(N, graphs[g], g_outs[g]);

    /* Collect all (t, k, tau_mask) blocks with 2*k - t == N, t >= 1, k < N */
    int blk_t[64], blk_k[64];
    uint32_t blk_tau[64];
    int total_blocks = 0;
    for (int t = 1; t <= N - 2; t += 2) {
        int k = (N + t) / 2;
        if (2 * k - t != N) continue;
        uint32_t types[64];
        int nt = enum_unlabeled_tournaments(t, types);
        for (int ti = 0; ti < nt; ++ti) {
            blk_t[total_blocks] = t;
            blk_k[total_blocks] = k;
            blk_tau[total_blocks] = types[ti];
            ++total_blocks;
        }
    }

    FILE *fp = fopen(out_path, "wb");
    if (!fp) { perror("fopen"); return 1; }
    uint64_t magic = 0x464C414754424C37ULL;
    uint32_t hdr[3] = { (uint32_t)N, (uint32_t)num_g, (uint32_t)total_blocks };
    fwrite(&magic, 8, 1, fp);
    fwrite(hdr, 4, 3, fp);
    fwrite(graphs, 4, (size_t)num_g, fp);

    uint64_t total_nnz = 0;
    for (int bi = 0; bi < total_blocks; ++bi) {
        int t = blk_t[bi], k = blk_k[bi];
        uint32_t tau_mask = blk_tau[bi];
        uint32_t flags[MAX_F];
        int m = enum_flags_for_type(k, t, tau_mask, flags);
        uint32_t denom = falling_fact(N, t) * nCr(N - t, k - t) * nCr(N - k, k - t);

        /* Compute per-graph sparse lists */
        SpEntry **per_g = (SpEntry **)calloc((size_t)num_g, sizeof(SpEntry *));
        uint32_t *per_g_cnt = (uint32_t *)calloc((size_t)num_g, sizeof(uint32_t));
        uint32_t *mat = (uint32_t *)malloc((size_t)(m * m) * sizeof(uint32_t));
        uint32_t blk_nnz = 0;

        for (int g = 0; g < num_g; ++g) {
            memset(mat, 0, (size_t)(m * m) * sizeof(uint32_t));
            ProdCtx ctx = { N, t, k, m, tau_mask, g_outs[g], flags, mat };
            int theta[MAX_N + 2];
            dfs_theta(&ctx, 0, 0, theta);
            uint32_t cnt = 0;
            for (int i = 0; i < m * m; ++i) if (mat[i] > 0) ++cnt;
            per_g_cnt[g] = cnt;
            blk_nnz += cnt;
            if (cnt > 0) {
                per_g[g] = (SpEntry *)malloc((size_t)cnt * sizeof(SpEntry));
                uint32_t pos = 0;
                for (int i = 0; i < m; ++i) {
                    for (int j = 0; j < m; ++j) {
                        uint32_t v = mat[i * m + j];
                        if (v > 0) {
                            per_g[g][pos].a = (uint16_t)i;
                            per_g[g][pos].b = (uint16_t)j;
                            per_g[g][pos].v = v;
                            ++pos;
                        }
                    }
                }
            }
        }
        uint32_t bhdr[6] = { (uint32_t)t, (uint32_t)k, tau_mask, (uint32_t)m, denom, blk_nnz };
        fwrite(bhdr, 4, 6, fp);
        for (int g = 0; g < num_g; ++g) {
            fwrite(&per_g_cnt[g], 4, 1, fp);
            if (per_g_cnt[g] > 0) {
                fwrite(per_g[g], sizeof(SpEntry), per_g_cnt[g], fp);
                free(per_g[g]);
            }
        }
        free(per_g);
        free(per_g_cnt);
        free(mat);
        total_nnz += blk_nnz;
        printf("  blk %2d: t=%d k=%d tau=0x%x m=%3d denom=%4u nnz=%u\n", bi, t, k, tau_mask, m, denom, blk_nnz);
    }
    fclose(fp);
    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("[DONE TournTables N=%d] |T_%d|=%d blocks=%d total_nnz=%llu in %.3fs -> %s\n",
           N, N, num_g, total_blocks, (unsigned long long)total_nnz, dt, out_path);
    return 0;
}
