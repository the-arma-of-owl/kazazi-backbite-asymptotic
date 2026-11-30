/*
 * advsearch.c -- adversarial search, in random dense graphs, for backbites Q -> Q'
 * between non-cyclic Hamiltonian paths whose Posa closures K(Q), K(Q') are far
 * apart in the 3-switch graph.
 *   D1: exists C in K(Q), C' in K(Q') with |C Δ C'| <= 6
 *   D2: exists a Hamiltonian cycle C'' 3-adjacent to some C in K(Q) and some C' in K(Q').
 * Usage: advsearch n p c seed iters
 *   generates G(n,p) conditioned on delta >= n/2 + c, then local search over
 *   Hamiltonian paths Q (moves: backbites at either end, 2-opt-type reversals)
 *   minimising the number of (C,C') pairs with |C Δ C'| <= 6.
 *   Every instance with zero such pairs is tested for D2.
 * Edge sets are bitsets of n*n bits (n <= 64).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define NM 64
static int n;
static uint64_t adj[NM];
static inline int A(int u, int v) { return (adj[u] >> v) & 1; }
static uint64_t rng_s;
static inline uint64_t rnd(void) { rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; return rng_s; }

/* cycle as neighbour pairs: nb[v][0], nb[v][1] ; edge set as bitset per vertex */
typedef struct { uint64_t e[NM]; } eset;   /* e[u] bit v set iff uv in set */
static inline void eset_add(eset *s, int u, int v) { s->e[u] |= 1ULL << v; s->e[v] |= 1ULL << u; }
static inline void eset_del(eset *s, int u, int v) { s->e[u] &= ~(1ULL << v); s->e[v] &= ~(1ULL << u); }
static int common(const eset *x, const eset *y) { int c = 0; for (int u = 0; u < n; u++) c += __builtin_popcountll(x->e[u] & y->e[u]); return c / 2; }

static void path_eset(const int *q, eset *s) { memset(s, 0, sizeof *s); for (int i = 0; i + 1 < n; i++) eset_add(s, q[i], q[i + 1]); }

/* K(Q): crossing cycles (Q non-cyclic). returns count; cycles as vertex sequences */
static int buildK(const int *q, int cyc[][NM], eset *ks) {
    int m = 0, a = q[0], b = q[n - 1];
    for (int i = 1; i + 2 < n; i++)
        if (A(a, q[i + 1]) && A(b, q[i])) {
            int t = 0;
            for (int s = 0; s <= i; s++) cyc[m][t++] = q[s];
            for (int s = n - 1; s >= i + 1; s--) cyc[m][t++] = q[s];
            memset(&ks[m], 0, sizeof(eset));
            for (int s = 0; s < n; s++) eset_add(&ks[m], cyc[m][s], cyc[m][(s + 1) % n]);
            m++;
        }
    return m;
}

static int KC1[NM][NM], KC2[NM][NM];
static eset KS1[NM], KS2[NM];

/* count pairs with |C ∩ C'| >= n-3 */
static int d1pairs(int m1, int m2) {
    int c = 0;
    for (int x = 0; x < m1; x++) for (int y = 0; y < m2; y++) if (common(&KS1[x], &KS2[y]) >= n - 3) c++;
    return c;
}

/* D2 test: enumerate all 2-/3-switch neighbours C'' of each C in K1, check against K2 */
static int test_d2(int m1, int m2) {
    for (int x = 0; x < m1; x++) {
        const int *v = KC1[x];
        for (int p0 = 0; p0 < n; p0++) for (int p1 = p0 + 1; p1 < n; p1++) {
            /* 2-opt */
            {
                int x1 = v[p0], y1 = v[(p0 + 1) % n], x2 = v[p1], y2 = v[(p1 + 1) % n];
                if (p1 != p0 + 1 && !(p0 == 0 && p1 == n - 1) && A(x1, x2) && A(y1, y2)) {
                    eset t = KS1[x]; eset_del(&t, x1, y1); eset_del(&t, x2, y2); eset_add(&t, x1, x2); eset_add(&t, y1, y2);
                    for (int y = 0; y < m2; y++) if (common(&t, &KS2[y]) >= n - 3) return 1;
                }
            }
            for (int p2 = p1 + 1; p2 < n; p2++) {
                int a1 = v[(p0 + 1) % n], a2 = v[p1], b1 = v[(p1 + 1) % n], b2 = v[p2], c1 = v[(p2 + 1) % n], c2 = v[p0];
                int E[4][6] = {{c2, a2, a1, b2, b1, c1}, {c2, b1, b2, a1, a2, c1}, {c2, b1, b2, a2, a1, c1}, {c2, b2, b1, a1, a2, c1}};
                for (int tt = 0; tt < 4; tt++) {
                    int *e = E[tt];
                    if (!(A(e[0], e[1]) && A(e[2], e[3]) && A(e[4], e[5]))) continue;
                    eset t = KS1[x];
                    eset_del(&t, c2, a1); eset_del(&t, a2, b1); eset_del(&t, b2, c1);
                    eset_add(&t, e[0], e[1]); eset_add(&t, e[2], e[3]); eset_add(&t, e[4], e[5]);
                    for (int y = 0; y < m2; y++) if (common(&t, &KS2[y]) >= n - 3) return 1;
                }
            }
        }
    }
    return 0;
}

/* score of a path q: over all valid nc-nc backbites at both ends, the minimum number
 * of D1-pairs (we want some backbite with 0). returns min, and the target index */
static int score(const int *q, int *bestend, int *bestk) {
    int best = 1 << 30;
    if (A(q[0], q[n - 1])) return best; /* cyclic */
    for (int end = 0; end < 2; end++) {
        int r[NM];
        for (int s = 0; s < n; s++) r[s] = end ? q[n - 1 - s] : q[s];
        int m1 = buildK(r, KC1, KS1);
        for (int k = 2; k < n - 1; k++) {
            if (!A(r[0], r[k])) continue;
            int r2[NM], t = 0;
            for (int s = k - 1; s >= 0; s--) r2[t++] = r[s];
            for (int s = k; s < n; s++) r2[t++] = r[s];
            if (A(r2[0], r2[n - 1])) continue;
            int m2 = buildK(r2, KC2, KS2);
            int c = d1pairs(m1, m2);
            if (c < best) { best = c; *bestend = end; *bestk = k; }
        }
    }
    return best;
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: n p c seed iters\n"); return 1; }
    n = atoi(argv[1]); double p = atof(argv[2]); int c = atoi(argv[3]); rng_s = strtoull(argv[4], 0, 10) * 2654435761ULL + 12345; long iters = atol(argv[5]);
    int need = (n + 1) / 2 + c; if (n % 2 == 0) need = n / 2 + c;
    int tries = 0;
    if (argc > 6) { /* graph given as graph6 */
        const char *g = argv[6]; n = g[0] - 63; memset(adj, 0, sizeof adj);
        const char *pp = g + 1; int val = 0, nb = 0;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) { if (!nb) { val = *pp++ - 63; nb = 6; } nb--; if (val >> nb & 1) { adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; } }
        int md = n; for (int i = 0; i < n; i++) { int d = __builtin_popcountll(adj[i]); if (d < md) md = d; }
        printf("given graph n=%d mindeg=%d\n", n, md);
        goto have_graph;
    }
    for (;;) {
        tries++;
        memset(adj, 0, sizeof adj);
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++)
            if ((double)(rnd() >> 11) / (double)(1ULL << 53) < p) { adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; }
        /* fix-up: raise low degrees by adding random edges */
        for (int pass = 0; pass < 4 * n; pass++) {
            int low = -1;
            for (int i = 0; i < n; i++) if (__builtin_popcountll(adj[i]) < need) { low = i; break; }
            if (low < 0) break;
            int cand[NM], nc = 0;
            for (int j = 0; j < n; j++) if (j != low && !A(low, j)) cand[nc++] = j;
            if (!nc) break;
            /* prefer a low-degree partner */
            int best = cand[rnd() % nc];
            for (int t = 0; t < 3; t++) { int j = cand[rnd() % nc]; if (__builtin_popcountll(adj[j]) < __builtin_popcountll(adj[best])) best = j; }
            adj[low] |= 1ULL << best; adj[best] |= 1ULL << low;
        }
        int md = n; for (int i = 0; i < n; i++) { int d = __builtin_popcountll(adj[i]); if (d < md) md = d; }
        long me = 0; for (int i = 0; i < n; i++) me += __builtin_popcountll(adj[i]);
        if (md >= need) { printf("graph after %d tries, mindeg=%d (need %d) edges=%ld\n", tries, md, need, me / 2); break; }
    }
have_graph:
    /* initial Hamiltonian path via randomized rotation-extension */
    int q[NM], pos[NM];
    int found = 0;
    while (!found) {
        int used[NM] = {0}, len = 1; q[0] = rnd() % n; used[q[0]] = 1;
        for (int steps = 0; steps < 100000 && len < n; steps++) {
            int last = q[len - 1];
            int cand[NM], nc = 0;
            for (int v = 0; v < n; v++) if (!used[v] && A(last, v)) cand[nc++] = v;
            if (nc) { int v = cand[rnd() % nc]; q[len++] = v; used[v] = 1; continue; }
            /* rotate */
            int opts[NM], no = 0;
            for (int i = 0; i + 2 < len; i++) if (A(last, q[i])) opts[no++] = i;
            if (!no) break;
            int i = opts[rnd() % no];
            /* reverse q[i+1..len-1] */
            for (int a = i + 1, b = len - 1; a < b; a++, b--) { int t = q[a]; q[a] = q[b]; q[b] = t; }
        }
        if (len == n) found = 1;
    }
    (void)pos;
    int be = 0, bk = 0;
    int cur = score(q, &be, &bk);
    long hits = 0, d2fail = 0;
    for (long it = 0; it < iters; it++) {
        int q2[NM]; memcpy(q2, q, sizeof q);
        /* random move: backbite at a random end, or reversal of interior segment with valid edges */
        int mv = rnd() % 3;
        if (mv < 2) {
            int r[NM]; for (int s = 0; s < n; s++) r[s] = mv ? q2[n - 1 - s] : q2[s];
            int opts[NM], no = 0;
            for (int k = 2; k < n; k++) if (A(r[0], r[k])) opts[no++] = k;
            if (!no) continue;
            int k = opts[rnd() % no];
            int t = 0; for (int s = k - 1; s >= 0; s--) q2[t++] = r[s]; for (int s = k; s < n; s++) q2[t++] = r[s];
        } else {
            int i = rnd() % (n - 1), j = rnd() % (n - 1); if (i > j) { int t = i; i = j; j = t; }
            if (j < i + 2) continue;
            /* reverse q2[i+1..j]: needs q[i]~q[j], q[i+1]~q[j+1] */
            if (j + 1 >= n) continue;
            if (!(A(q2[i], q2[j]) && A(q2[i + 1], q2[j + 1]))) continue;
            for (int a = i + 1, b = j; a < b; a++, b--) { int t = q2[a]; q2[a] = q2[b]; q2[b] = t; }
        }
        int e2, k2; int s2 = score(q2, &e2, &k2);
        if (s2 <= cur || (rnd() % 100) < 3) { memcpy(q, q2, sizeof q); cur = s2; be = e2; bk = k2; }
        if (cur == 0) {
            hits++;
            /* test D2 on the best backbite */
            int r[NM]; for (int s = 0; s < n; s++) r[s] = be ? q[n - 1 - s] : q[s];
            int m1 = buildK(r, KC1, KS1);
            int r2[NM], t = 0; for (int s = bk - 1; s >= 0; s--) r2[t++] = r[s]; for (int s = bk; s < n; s++) r2[t++] = r[s];
            int m2 = buildK(r2, KC2, KS2);
            int ok = test_d2(m1, m2);
            if (!ok) {
                d2fail++;
                printf("D2-FAIL it=%ld |K|=%d |K'|=%d Q=", it, m1, m2);
                for (int s = 0; s < n; s++) printf("%d%s", r[s], s + 1 < n ? "," : "");
                printf(" k=%d\n", bk);
                fflush(stdout);
            }
            if (hits <= 5 || hits % 50 == 0) { printf("hit %ld at it=%ld (|K|=%d,|K'|=%d) D2 %s\n", hits, it, m1, m2, ok ? "ok" : "FAIL"); fflush(stdout); }
            /* perturb away */
            cur = 1 << 30;
        }
    }
    printf("DONE hits(D1 fails)=%ld D2fails=%ld\n", hits, d2fail);
    /* print graph as adjacency rows for reproducibility */
    printf("GRAPH n=%d\n", n);
    for (int i = 0; i < n; i++) { printf("%d:", i); for (int j = 0; j < n; j++) if (A(i, j)) printf(" %d", j); printf("\n"); }
    return 0;
}
