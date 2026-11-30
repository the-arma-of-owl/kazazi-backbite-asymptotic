/*
 * hsw.c -- exact k-switch connectivity of the Hamiltonian-cycle space H_G.
 *
 * Reads graph6 lines on stdin.  For each graph G:
 *   - enumerates all Hamiltonian cycles (as undirected edge sets),
 *   - computes the components of the 2-switch graph (|H Δ H'| <= 4),
 *   - if disconnected: components of the 3-switch graph (|H Δ H'| <= 6),
 *   - if still disconnected: components of the 4-switch graph (sanity, Prop. 3).
 * Neighbours are generated directly: remove k cycle edges, reconnect the k
 * segments in every possible way, keep the result if all added edges are in G.
 *
 * Options:  -a   always compute level 3 (and 4 if needed) even if level 2 connected
 *           -4   always compute level 4 when level 3 is disconnected (default on)
 *           -v   print one line per graph
 *           -c   print component data for every disconnected level
 * Output lines:
 *   D2 <g6> N=<#cycles> c2=<#comp> sizes2=...  c3=... sizes3=... c4=...
 * and a summary at the end.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#ifndef NMAX
#define NMAX 12
#endif

#if NMAX <= 11
typedef uint64_t hkey_t;
#else
typedef unsigned __int128 hkey_t;
#endif

static int n;
static uint32_t adj[NMAX];
static hkey_t emask[NMAX][NMAX];

static uint8_t *seqs = NULL;
static hkey_t *keys = NULL;
static size_t ncyc = 0, capcyc = 0;

static uint32_t *htab = NULL;
static size_t hcap = 0, hmask = 0;
static uint32_t *par = NULL;
static size_t parcap = 0;

static inline uint64_t hashkey(hkey_t k) {
#if NMAX <= 11
    uint64_t x = (uint64_t)k;
#else
    uint64_t x = (uint64_t)k ^ ((uint64_t)(k >> 64) * 0x9E3779B97F4A7C15ULL);
#endif
    x ^= x >> 33; x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

static void die(const char *m) { fprintf(stderr, "FATAL: %s\n", m); exit(2); }

static uint8_t path[NMAX];

static size_t maxcyc_limit = 0; static int overflow = 0;
static void add_cycle(void) {
    if (maxcyc_limit && ncyc >= maxcyc_limit) { overflow = 1; return; }
    if (ncyc == capcyc) {
        capcyc = capcyc ? capcyc * 2 : 1024;
        seqs = realloc(seqs, capcyc * (size_t)n);
        keys = realloc(keys, capcyc * sizeof(hkey_t));
        if (!seqs || !keys) die("oom cycles");
    }
    memcpy(seqs + ncyc * (size_t)n, path, (size_t)n);
    hkey_t k = 0;
    for (int i = 0; i < n; i++) k |= emask[path[i]][path[(i + 1) % n]];
    keys[ncyc++] = k;
}

/* Hamiltonian cycles with path[0]=0 and path[1] < path[n-1] */
static void dfs(int depth, uint32_t visited) {
    int last = path[depth - 1];
    if (overflow) return;
    if (depth == n) {
        if ((adj[last] & 1u) && path[1] < path[n - 1]) add_cycle();
        return;
    }
    if (depth >= 2) {
        /* need an unvisited neighbour of 0 larger than path[1] to close */
        uint32_t closers = adj[0] & ~visited & ~((2u << path[1]) - 1u);
        if (!closers) return;
    }
    uint32_t cand = adj[last] & ~visited;
    while (cand) {
        int v = __builtin_ctz(cand);
        cand &= cand - 1;
        path[depth] = (uint8_t)v;
        dfs(depth + 1, visited | (1u << v));
    }
}

static void build_hash(void) {
    size_t need = 1;
    while (need < 2 * ncyc + 16) need <<= 1;
    if (need > hcap) {
        free(htab);
        htab = malloc(need * sizeof(uint32_t));
        if (!htab) die("oom hash");
        hcap = need;
    }
    hmask = need - 1;
    memset(htab, 0, need * sizeof(uint32_t));
    for (size_t i = 0; i < ncyc; i++) {
        size_t h = hashkey(keys[i]) & hmask;
        while (htab[h]) h = (h + 1) & hmask;
        htab[h] = (uint32_t)(i + 1);
    }
}

static inline int64_t lookup(hkey_t k) {
    size_t h = hashkey(k) & hmask;
    while (htab[h]) {
        uint32_t idx = htab[h] - 1;
        if (keys[idx] == k) return idx;
        h = (h + 1) & hmask;
    }
    return -1;
}

static inline uint32_t find(uint32_t x) {
    while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; }
    return x;
}
static size_t ncomp;
static inline void unite(uint32_t a, uint32_t b) {
    a = find(a); b = find(b);
    if (a == b) return;
    if (a < b) par[b] = a; else par[a] = b;
    ncomp--;
}

/* reconnection patterns for k segments: order of segments 0..k-2 after the
 * fixed segment k-1, with orientations; "pure" = no removed edge re-added
 * (as slot pairs). */
typedef struct { int ord[4]; int ori[4]; } pat_t;
static pat_t pats[5][64];
static int npat[5];

static void gen_patterns(int k) {
    int m = k - 1;
    int perm[4];
    for (int i = 0; i < m; i++) perm[i] = i;
    npat[k] = 0;
    /* iterate permutations via Heap-free simple recursion: use next_permutation */
    for (;;) {
        for (int mask = 0; mask < (1 << m); mask++) {
            /* slots: (s,0)=first_s, (s,1)=last_s.  removed edges: {(s,1),(s+1,0)} */
            int ok = 1, ident = 1;
            int prev_s = k - 1, prev_end = 1; /* last of fixed segment */
            int added[5][4]; int na = 0;
            for (int t = 0; t < m; t++) {
                int s = perm[t], o = (mask >> t) & 1;
                int ent = o ? 1 : 0, ex = o ? 0 : 1;
                added[na][0] = prev_s; added[na][1] = prev_end;
                added[na][2] = s; added[na][3] = ent; na++;
                prev_s = s; prev_end = ex;
            }
            added[na][0] = prev_s; added[na][1] = prev_end;
            added[na][2] = k - 1; added[na][3] = 0; na++;
            int reused = 0;
            for (int a = 0; a < na; a++) {
                int s1 = added[a][0], e1 = added[a][1], s2 = added[a][2], e2 = added[a][3];
                /* is it removed edge {(s,1),(s+1 mod k,0)} ? */
                int isrem = 0;
                if (e1 == 1 && e2 == 0 && s2 == (s1 + 1) % k) isrem = 1;
                if (e2 == 1 && e1 == 0 && s1 == (s2 + 1) % k) isrem = 1;
                if (isrem) reused++;
            }
            if (reused == na) ident = 1; else ident = 0;
            (void)ok;
            if (!ident && reused == 0) {
                pat_t *p = &pats[k][npat[k]++];
                for (int t = 0; t < m; t++) { p->ord[t] = perm[t]; p->ori[t] = (mask >> t) & 1; }
            }
        }
        /* next permutation */
        int i = m - 2;
        while (i >= 0 && perm[i] > perm[i + 1]) i--;
        if (i < 0) break;
        int j = m - 1;
        while (perm[j] < perm[i]) j--;
        int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        for (int a = i + 1, b = m - 1; a < b; a++, b--) { tmp = perm[a]; perm[a] = perm[b]; perm[b] = tmp; }
    }
}

static long long nlookups = 0;

/* process all pure k-reconnections of cycle c */
static void neighbours_k(size_t c, int k) {
    const uint8_t *v = seqs + c * (size_t)n;
    hkey_t key = keys[c];
    int p[4];
    int first[4], last[4];
    /* positions p0<p1<...<p_{k-1} in [0,n-1]; edge at position p is (v[p], v[p+1 mod n]) */
    int idx[4];
    for (int i = 0; i < k; i++) idx[i] = i;
    for (;;) {
        for (int i = 0; i < k; i++) p[i] = idx[i];
        hkey_t rem = 0;
        for (int i = 0; i < k; i++) rem ^= emask[v[p[i]]][v[(p[i] + 1) % n]];
        for (int s = 0; s < k - 1; s++) { first[s] = v[(p[s] + 1) % n]; last[s] = v[p[s + 1]]; }
        first[k - 1] = v[(p[k - 1] + 1) % n]; last[k - 1] = v[p[0]];
        for (int q = 0; q < npat[k]; q++) {
            const pat_t *pt = &pats[k][q];
            int prev = last[k - 1];
            hkey_t addm = 0; int ok = 1;
            for (int t = 0; t < k - 1; t++) {
                int s = pt->ord[t];
                int ent = pt->ori[t] ? last[s] : first[s];
                int ex = pt->ori[t] ? first[s] : last[s];
                if (!(adj[prev] >> ent & 1u)) { ok = 0; break; }
                addm ^= emask[prev][ent];
                prev = ex;
            }
            if (!ok) continue;
            if (!(adj[prev] >> first[k - 1] & 1u)) continue;
            addm ^= emask[prev][first[k - 1]];
            hkey_t nk = key ^ rem ^ addm;
            if (nk == key) continue;
            nlookups++;
            int64_t j = lookup(nk);
            if (j < 0) {
                fprintf(stderr, "lookup failed: k=%d cycle %zu\n", k, c);
                die("lookup failed (bug)");
            }
            unite((uint32_t)c, (uint32_t)j);
        }
        /* next combination */
        int i = k - 1;
        while (i >= 0 && idx[i] == n - k + i) i--;
        if (i < 0) break;
        idx[i]++;
        for (int j2 = i + 1; j2 < k; j2++) idx[j2] = idx[j2 - 1] + 1;
    }
}

static size_t run_level(int k) {
    for (size_t c = 0; c < ncyc && ncomp > 1; c++) neighbours_k(c, k);
    return ncomp;
}

static char *comp_sizes(char *buf, size_t bufsz) {
    /* sizes of components, sorted descending, as comma list */
    uint32_t *cnt = calloc(ncyc, sizeof(uint32_t));
    for (size_t i = 0; i < ncyc; i++) cnt[find((uint32_t)i)]++;
    size_t m = 0;
    uint32_t *sz = malloc(ncyc * sizeof(uint32_t));
    for (size_t i = 0; i < ncyc; i++) if (cnt[i]) sz[m++] = cnt[i];
    /* sort desc */
    for (size_t a = 1; a < m; a++) { uint32_t x = sz[a]; size_t b = a; while (b > 0 && sz[b - 1] < x) { sz[b] = sz[b - 1]; b--; } sz[b] = x; }
    size_t off = 0; buf[0] = 0;
    for (size_t a = 0; a < m && off + 24 < bufsz; a++) off += (size_t)snprintf(buf + off, bufsz - off, a ? ",%u" : "%u", sz[a]);
    if (m > 0 && off + 24 >= bufsz) snprintf(buf + off, bufsz - off, ",...");
    free(cnt); free(sz);
    return buf;
}

static int parse_g6(const char *s) {
    if (s[0] < 63 || s[0] > 126) return -1;
    n = s[0] - 63;
    if (n > NMAX) die("n too large for NMAX");
    memset(adj, 0, sizeof(adj));
    int bit = 0; const char *p = s + 1;
    int val = 0, nb = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (nb == 0) { val = *p++ - 63; nb = 6; }
            nb--;
            if (val >> nb & 1) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
            bit++;
        }
    return n;
}

int main(int argc, char **argv) {
    int always3 = 0, verbose = 0, compdata = 1;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-a")) always3 = 1;
        else if (!strcmp(argv[i], "-v")) verbose = 1;
        else if (!strcmp(argv[i], "-q")) compdata = 0;
        else if (!strcmp(argv[i], "-m") && i + 1 < argc) maxcyc_limit = (size_t)atoll(argv[++i]);
    }
    for (int k = 2; k <= 4; k++) gen_patterns(k);
    fprintf(stderr, "pure patterns: k=2:%d k=3:%d k=4:%d\n", npat[2], npat[3], npat[4]);
    char line[256];
    long long ngraphs = 0, nfail2 = 0, nfail3 = 0, nfail4 = 0, totcyc = 0, maxcyc = 0, nnoham = 0;
    char buf2[4096], buf3[4096];
    clock_t t0 = clock();
    int lastn = -1;
    while (fgets(line, sizeof line, stdin)) {
        size_t L = strlen(line);
        while (L && (line[L - 1] == '\n' || line[L - 1] == '\r')) line[--L] = 0;
        if (!L || line[0] == '>') continue;
        if (parse_g6(line) < 0) continue;
        if (n != lastn) {
            int e = 0;
            for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
                hkey_t one = 1;
                emask[i][j] = emask[j][i] = one << e; e++;
            }
            lastn = n;
            /* sequence stride depends on n: drop old buffers */
            free(seqs); seqs = NULL; free(keys); keys = NULL; capcyc = 0; ncyc = 0;
        }
        ngraphs++;
        if (ngraphs % 20000 == 0) { fprintf(stderr, "progress graphs=%lld fail2=%lld fail3=%lld time=%.0fs\n", ngraphs, nfail2, nfail3, (double)(clock() - t0) / CLOCKS_PER_SEC); fflush(stderr); }
        ncyc = 0; path[0] = 0;
        overflow = 0;
        dfs(1, 1u);
        if (overflow) { printf("SKIP %s N>%zu\n", line, maxcyc_limit); fflush(stdout); continue; }
        totcyc += (long long)ncyc;
        if ((long long)ncyc > maxcyc) maxcyc = (long long)ncyc;
        if (ncyc == 0) { nnoham++; if (verbose) printf("G %s N=0\n", line); continue; }
        if (ncyc > parcap) { parcap = ncyc; par = realloc(par, parcap * sizeof(uint32_t)); if (!par) die("oom par"); }
        build_hash();
        for (size_t i = 0; i < ncyc; i++) par[i] = (uint32_t)i;
        ncomp = ncyc;
        size_t c2 = run_level(2);
        size_t c3 = 0, c4 = 0;
        int did3 = 0, did4 = 0;
        if (c2 > 1) {
            nfail2++;
            if (compdata) comp_sizes(buf2, sizeof buf2); else buf2[0] = 0;
        }
        if (c2 > 1 || always3) {
            c3 = run_level(3); did3 = 1;
            if (c3 > 1) {
                nfail3++;
                if (compdata) comp_sizes(buf3, sizeof buf3); else buf3[0] = 0;
                c4 = run_level(4); did4 = 1;
                if (c4 > 1) nfail4++;
            }
        }
        if (c2 > 1 || verbose) {
            printf("%s %s N=%zu c2=%zu", c2 > 1 ? "D2" : "G", line, ncyc, c2);
            if (c2 > 1 && compdata) printf(" sizes2=%s", buf2);
            if (did3) printf(" c3=%zu", c3);
            if (did3 && c3 > 1 && compdata) printf(" sizes3=%s", buf3);
            if (did4) printf(" c4=%zu", c4);
            printf("\n");
            fflush(stdout);
        }
    }
    double secs = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("SUMMARY graphs=%lld noham=%lld totcycles=%lld maxcycles=%lld fail2=%lld fail3=%lld fail4=%lld lookups=%lld time=%.1fs\n",
           ngraphs, nnoham, totcyc, maxcyc, nfail2, nfail3, nfail4, nlookups, secs);
    return 0;
}
