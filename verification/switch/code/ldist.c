/*
 * ldist.c -- exact 3-switch distance between K(Q) and K(Q') for backbites
 * Q -> Q' between non-cyclic Hamiltonian paths (K = Posa closures).
 * Per graph prints: g6, #cycles, #nc-nc backbite pairs, histogram of distances.
 * Input graph6 on stdin.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define NMAX 12
typedef unsigned __int128 hk_t;

static int n;
static uint32_t adj[NMAX];
static hk_t em[NMAX][NMAX];
static inline int popc(hk_t x) { return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64)); }
static inline uint64_t hashkey(hk_t k) {
    uint64_t x = (uint64_t)k ^ ((uint64_t)(k >> 64) * 0x9E3779B97F4A7C15ULL);
    x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33;
    return x;
}

static uint8_t *seqs; static hk_t *keys; static size_t ncyc, capc;
static uint32_t *htab; static size_t hmask;
static uint8_t path[NMAX];

static void addc(void) {
    if (ncyc == capc) { capc = capc ? 2 * capc : 1024; seqs = realloc(seqs, capc * NMAX); keys = realloc(keys, capc * sizeof(hk_t)); }
    memcpy(seqs + ncyc * NMAX, path, n);
    hk_t k = 0; for (int i = 0; i < n; i++) k |= em[path[i]][path[(i + 1) % n]];
    keys[ncyc++] = k;
}
static void dfsc(int d, uint32_t vis) {
    int last = path[d - 1];
    if (d == n) { if ((adj[last] & 1) && path[1] < path[n - 1]) addc(); return; }
    uint32_t c = adj[last] & ~vis;
    while (c) { int v = __builtin_ctz(c); c &= c - 1; path[d] = v; dfsc(d + 1, vis | (1u << v)); }
}
static int64_t lookup(hk_t k) {
    size_t h = hashkey(k) & hmask;
    while (htab[h]) { uint32_t i = htab[h] - 1; if (keys[i] == k) return i; h = (h + 1) & hmask; }
    return -1;
}

/* CSR adjacency of 3-switch graph */
static uint32_t *aoff, *alist; static size_t alen, acap;
static void push(uint32_t x) { if (alen == acap) { acap = acap ? 2 * acap : 4096; alist = realloc(alist, acap * 4); } alist[alen++] = x; }

static void gen3(const uint8_t *v, hk_t key, void (*cb)(hk_t)) {
    for (int p0 = 0; p0 < n; p0++)
        for (int p1 = p0 + 1; p1 < n; p1++) {
            int x1 = v[p0], y1 = v[(p0 + 1) % n], x2 = v[p1], y2 = v[(p1 + 1) % n];
            if ((adj[x1] >> x2 & 1) && (adj[y1] >> y2 & 1)) {
                hk_t k = key ^ em[x1][y1] ^ em[x2][y2] ^ em[x1][x2] ^ em[y1][y2];
                if (k != key) cb(k);
            }
            for (int p2 = p1 + 1; p2 < n; p2++) {
                int a1 = v[(p0 + 1) % n], a2 = v[p1], b1 = v[(p1 + 1) % n], b2 = v[p2], c1 = v[(p2 + 1) % n], c2 = v[p0];
                hk_t rem = em[c2][a1] ^ em[a2][b1] ^ em[b2][c1];
                int E[4][6] = {{c2, a2, a1, b2, b1, c1}, {c2, b1, b2, a1, a2, c1}, {c2, b1, b2, a2, a1, c1}, {c2, b2, b1, a1, a2, c1}};
                for (int t = 0; t < 4; t++) {
                    int *e = E[t];
                    if ((adj[e[0]] >> e[1] & 1) && (adj[e[2]] >> e[3] & 1) && (adj[e[4]] >> e[5] & 1)) {
                        hk_t k = key ^ rem ^ em[e[0]][e[1]] ^ em[e[2]][e[3]] ^ em[e[4]][e[5]];
                        if (k != key) cb(k);
                    }
                }
            }
        }
}
static void cb_push(hk_t k) { int64_t j = lookup(k); if (j < 0) { fprintf(stderr, "bug lookup\n"); exit(2); } push((uint32_t)j); }

static int buildK(const uint8_t *q, int64_t *out) {
    int m = 0, a = q[0], b = q[n - 1];
    hk_t pk = 0; for (int i = 0; i + 1 < n; i++) pk |= em[q[i]][q[i + 1]];
    if (adj[a] >> b & 1) out[m++] = lookup(pk | em[a][b]);
    for (int i = 1; i + 2 < n; i++)
        if ((adj[a] >> q[i + 1] & 1) && (adj[b] >> q[i] & 1)) out[m++] = lookup(pk ^ em[q[i]][q[i + 1]] ^ em[a][q[i + 1]] ^ em[b][q[i]]);
    for (int i = 0; i < m; i++) if (out[i] < 0) { fprintf(stderr, "bug K\n"); exit(2); }
    return m;
}

static int *dist; static uint32_t *queue; static int *mark; static int markgen = 0;
static long long hist[64]; static long long npairs;
static int maxd_graph;
static int bfs(int64_t *S, int ms, int64_t *T, int mt) {
    markgen++;
    for (int i = 0; i < mt; i++) mark[T[i]] = markgen;
    for (int i = 0; i < ms; i++) if (mark[S[i]] == markgen) return 0;
    /* dist array reset lazily via stamp */
    static int *stamp = NULL; static size_t stcap = 0; static int sg = 0;
    if (stcap < ncyc) { stamp = realloc(stamp, ncyc * sizeof(int)); memset(stamp, 0, ncyc * sizeof(int)); stcap = ncyc; }
    sg++;
    size_t qh = 0, qt = 0;
    for (int i = 0; i < ms; i++) if (stamp[S[i]] != sg) { stamp[S[i]] = sg; dist[S[i]] = 0; queue[qt++] = (uint32_t)S[i]; }
    while (qh < qt) {
        uint32_t x = queue[qh++];
        for (uint32_t e = aoff[x]; e < aoff[x + 1]; e++) {
            uint32_t y = alist[e];
            if (stamp[y] == sg) continue;
            stamp[y] = sg; dist[y] = dist[x] + 1;
            if (mark[y] == markgen) return dist[y];
            queue[qt++] = y;
        }
    }
    return 63; /* unreachable */
}

static int64_t K1[NMAX + 2], K2[NMAX + 2];
static int printed = 0;
static const char *g6;
static void proc_path(void) {
    int a = path[0], b = path[n - 1];
    if (adj[a] >> b & 1) return;
    int m1 = buildK(path, K1);
    for (int end = 0; end < 2; end++) {
        uint8_t q[NMAX];
        if (end == 0) memcpy(q, path, n); else for (int s = 0; s < n; s++) q[s] = path[n - 1 - s];
        int m1b = end == 0 ? m1 : buildK(q, K1); (void)m1b;
        for (int k = 2; k < n - 1; k++) {
            if (!(adj[q[0]] >> q[k] & 1)) continue;
            uint8_t r[NMAX]; int t = 0;
            for (int s = k - 1; s >= 0; s--) r[t++] = q[s];
            for (int s = k; s < n; s++) r[t++] = q[s];
            if (adj[r[0]] >> r[n - 1] & 1) continue;
            int m2 = buildK(r, K2);
            int d = bfs(K1, m1, K2, m2);
            hist[d]++; npairs++;
            if (d > maxd_graph) maxd_graph = d;
            if (d >= 3 && printed < 20) {
                printed++;
                printf("  d=%d Q=", d); for (int s = 0; s < n; s++) printf("%d%s", q[s], s + 1 < n ? "," : "");
                printf(" target=%d\n", q[k]);
            }
        }
    }
}
static void dfsp(int d, uint32_t vis) {
    if (d == n) { if (path[0] < path[n - 1]) proc_path(); return; }
    uint32_t c = adj[path[d - 1]] & ~vis;
    while (c) { int v = __builtin_ctz(c); c &= c - 1; path[d] = v; dfsp(d + 1, vis | (1u << v)); }
}

int main(int argc, char **argv) {
    int only = argc > 1 ? atoi(argv[1]) : 0; /* if 1: print only graphs with maxd>=3 */
    char line[256]; int lastn = -1;
    long long ghist[64] = {0};
    while (fgets(line, sizeof line, stdin)) {
        size_t L = strlen(line);
        while (L && (line[L - 1] == '\n' || line[L - 1] == '\r')) line[--L] = 0;
        if (!L || line[0] == '>') continue;
        n = line[0] - 63; memset(adj, 0, sizeof adj);
        const char *p = line + 1; int val = 0, nb = 0;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) { if (!nb) { val = *p++ - 63; nb = 6; } nb--; if (val >> nb & 1) { adj[i] |= 1u << j; adj[j] |= 1u << i; } }
        if (n != lastn) { int e = 0; for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { hk_t one = 1; em[i][j] = em[j][i] = one << e; e++; } lastn = n; }
        g6 = line;
        ncyc = 0; path[0] = 0; dfsc(1, 1u);
        size_t hs = 1; while (hs < 2 * ncyc + 16) hs <<= 1;
        htab = realloc(htab, hs * 4); memset(htab, 0, hs * 4); hmask = hs - 1;
        for (size_t i = 0; i < ncyc; i++) { size_t h = hashkey(keys[i]) & hmask; while (htab[h]) h = (h + 1) & hmask; htab[h] = (uint32_t)(i + 1); }
        aoff = realloc(aoff, (ncyc + 1) * 4); alen = 0;
        for (size_t i = 0; i < ncyc; i++) { aoff[i] = (uint32_t)alen; gen3(seqs + i * NMAX, keys[i], cb_push); }
        aoff[ncyc] = (uint32_t)alen;
        dist = realloc(dist, ncyc * sizeof(int)); queue = realloc(queue, ncyc * 4);
        mark = realloc(mark, ncyc * sizeof(int)); memset(mark, 0, ncyc * sizeof(int)); markgen = 0;
        long long before[64]; memcpy(before, hist, sizeof hist);
        maxd_graph = 0; printed = 0;
        if (!only) printf("G %s N=%zu\n", g6, ncyc);
        for (int s = 0; s < n; s++) { path[0] = s; dfsp(1, 1u << s); }
        ghist[maxd_graph]++;
        if (!only || maxd_graph >= 3) {
            printf("GRAPH %s N=%zu maxd=%d hist:", g6, ncyc, maxd_graph);
            for (int d = 0; d < 64; d++) if (hist[d] - before[d]) printf(" %d:%lld", d, hist[d] - before[d]);
            printf("\n");
        }
    }
    printf("SUMMARY pairs=%lld dist-hist:", npairs);
    for (int d = 0; d < 64; d++) if (hist[d]) printf(" %d:%lld", d, hist[d]);
    printf("  graphs-by-maxd:");
    for (int d = 0; d < 64; d++) if (ghist[d]) printf(" %d:%lld", d, ghist[d]);
    printf("\n");
    return 0;
}
