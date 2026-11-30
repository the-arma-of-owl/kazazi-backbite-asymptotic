/*
 * llcheck.c -- test the "local lemma" for 3-switches along backbites.
 *
 * For a Hamiltonian path Q, K(Q) = set of Hamiltonian cycles C with
 * |E(C) \ E(Q)| <= 2 and C containing all but at most one edge of Q
 * (closure if cyclic, Posa crossings).  For every backbite Q -> Q' we compute
 *   dist1: exists C in K(Q), C' in K(Q') with |C Δ C'| <= 6
 *   dist2: exists C'' (Hamiltonian cycle) 3-switch-adjacent to some C in K(Q)
 *          and to some C' in K(Q').
 * Reports counts; prints pairs that fail dist2.
 * Input: graph6 on stdin.  Option -o : require only Ore (just reports).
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

/* K(Q): cycles as (key, sequence) */
typedef struct { hk_t key; uint8_t seq[NMAX]; } cyc_t;

static int buildK(const uint8_t *q, cyc_t *out) {
    int m = 0;
    int a = q[0], b = q[n - 1];
    hk_t pk = 0;
    for (int i = 0; i + 1 < n; i++) pk |= em[q[i]][q[i + 1]];
    if (adj[a] >> b & 1) {
        out[m].key = pk | em[a][b];
        memcpy(out[m].seq, q, n);
        m++;
    }
    /* crossings: remove q_i q_{i+1} (0-based i, 1..n-3), add a q_{i+1}, b q_i */
    for (int i = 1; i + 2 < n; i++) {
        if ((adj[a] >> q[i + 1] & 1) && (adj[b] >> q[i] & 1)) {
            hk_t k = pk ^ em[q[i]][q[i + 1]] ^ em[a][q[i + 1]] ^ em[b][q[i]];
            out[m].key = k;
            /* cycle: q0..qi, b=q_{n-1}, q_{n-2}..q_{i+1} */
            int t = 0;
            for (int s = 0; s <= i; s++) out[m].seq[t++] = q[s];
            for (int s = n - 1; s >= i + 1; s--) out[m].seq[t++] = q[s];
            m++;
        }
    }
    return m;
}

/* pure 3-opt reconnections of a cycle seq; callback on new keys */
static hk_t nb[200000];
static int nnb;
static void nbr3(const uint8_t *v, hk_t key) {
    /* includes 2-opt and 3-opt (all non-identity reconnections) */
    for (int p0 = 0; p0 < n; p0++)
        for (int p1 = p0 + 1; p1 < n; p1++) {
            /* 2-opt */
            {
                int x1 = v[p0], y1 = v[(p0 + 1) % n], x2 = v[p1], y2 = v[(p1 + 1) % n];
                if ((adj[x1] >> x2 & 1) && (adj[y1] >> y2 & 1)) {
                    hk_t k = key ^ em[x1][y1] ^ em[x2][y2] ^ em[x1][x2] ^ em[y1][y2];
                    if (k != key) nb[nnb++] = k;
                }
            }
            for (int p2 = p1 + 1; p2 < n; p2++) {
                int a1 = v[(p0 + 1) % n], a2 = v[p1];
                int b1 = v[(p1 + 1) % n], b2 = v[p2];
                int c1 = v[(p2 + 1) % n], c2 = v[p0];
                hk_t rem = em[c2][a1] ^ em[a2][b1] ^ em[b2][c1];
                /* #4: c2-a2, a1-b2, b1-c1 */
                int E[4][6] = {
                    {c2, a2, a1, b2, b1, c1},
                    {c2, b1, b2, a1, a2, c1},
                    {c2, b1, b2, a2, a1, c1},
                    {c2, b2, b1, a1, a2, c1}};
                for (int t = 0; t < 4; t++) {
                    int *e = E[t];
                    if ((adj[e[0]] >> e[1] & 1) && (adj[e[2]] >> e[3] & 1) && (adj[e[4]] >> e[5] & 1)) {
                        hk_t k = key ^ rem ^ em[e[0]][e[1]] ^ em[e[2]][e[3]] ^ em[e[4]][e[5]];
                        if (k != key && popc(k) == n) nb[nnb++] = k;
                    }
                }
            }
        }
}

static long long npaths, nnc, npairs, fail1, fail2, maxfail;
static int printed;
static const char *g6cur;

static uint8_t path[NMAX];
static cyc_t KQ[NMAX + 2], KQ2[NMAX + 2];

static void process_path(void) {
    /* path from path[0] to path[n-1] with path[0] < path[n-1] (each unordered path once) */
    int a = path[0], b = path[n - 1];
    npaths++;
    if (adj[a] >> b & 1) return; /* cyclic: handled trivially */
    nnc++;
    int mK = buildK(path, KQ);
    if (mK == 0) { printf("NOCROSS %s\n", g6cur); return; }
    /* backbites at both ends */
    for (int end = 0; end < 2; end++) {
        uint8_t q[NMAX];
        if (end == 0) memcpy(q, path, n);
        else for (int s = 0; s < n; s++) q[s] = path[n - 1 - s];
        int e0 = q[0];
        for (int k = 2; k < n - 1; k++) { /* 0-based target q[k], k>=2; k=n-1 would need e0~b */
            if (!(adj[e0] >> q[k] & 1)) continue;
            /* Q' = q[k-1] ... q[0] q[k] ... q[n-1] */
            uint8_t r[NMAX]; int t = 0;
            for (int s = k - 1; s >= 0; s--) r[t++] = q[s];
            for (int s = k; s < n; s++) r[t++] = q[s];
            if (adj[r[0]] >> r[n - 1] & 1) continue; /* Q' cyclic: easy case */
            npairs++;
            int mK2 = buildK(r, KQ2);
            int ok1 = 0;
            for (int x = 0; x < mK && !ok1; x++)
                for (int y = 0; y < mK2; y++)
                    if (popc(KQ[x].key ^ KQ2[y].key) <= 6) { ok1 = 1; break; }
            if (ok1) continue;
            fail1++;
            int ok2 = 0;
            for (int x = 0; x < mK && !ok2; x++) {
                nnb = 0;
                nbr3(KQ[x].seq, KQ[x].key);
                for (int z = 0; z < nnb && !ok2; z++)
                    for (int y = 0; y < mK2; y++)
                        if (popc(nb[z] ^ KQ2[y].key) <= 6) { ok2 = 1; break; }
            }
            if (!ok2) {
                fail2++;
                if (printed < 50) {
                    printed++;
                    printf("FAIL2 %s Q=", g6cur);
                    for (int s = 0; s < n; s++) printf("%d%s", q[s], s + 1 < n ? "," : "");
                    printf(" target=%d |K(Q)|=%d |K(Q')|=%d\n", q[k], mK, mK2);
                }
            }
        }
    }
}

static void dfs(int depth, uint32_t vis) {
    if (depth == n) {
        if (path[0] < path[n - 1]) process_path();
        return;
    }
    uint32_t c = adj[path[depth - 1]] & ~vis;
    while (c) {
        int v = __builtin_ctz(c); c &= c - 1;
        path[depth] = v;
        dfs(depth + 1, vis | (1u << v));
    }
}

int main(void) {
    char line[256];
    long long ng = 0;
    int lastn = -1;
    while (fgets(line, sizeof line, stdin)) {
        size_t L = strlen(line);
        while (L && (line[L - 1] == '\n' || line[L - 1] == '\r')) line[--L] = 0;
        if (!L || line[0] == '>') continue;
        n = line[0] - 63;
        memset(adj, 0, sizeof adj);
        const char *p = line + 1; int val = 0, nbits = 0;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
            if (!nbits) { val = *p++ - 63; nbits = 6; }
            nbits--;
            if (val >> nbits & 1) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
        }
        if (n != lastn) {
            int e = 0;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { hk_t one = 1; em[i][j] = em[j][i] = one << e; e++; }
            lastn = n;
        }
        g6cur = line;
        ng++;
        long long f2before = fail2;
        for (int s = 0; s < n; s++) { path[0] = s; dfs(1, 1u << s); }
        if (fail2 - f2before > maxfail) maxfail = fail2 - f2before;
    }
    printf("SUMMARY graphs=%lld paths=%lld noncyclic=%lld nc_nc_backbites=%lld fail1=%lld fail2=%lld\n",
           ng, npaths, nnc, npairs, fail1, fail2);
    return 0;
}
