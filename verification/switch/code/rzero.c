/*
 * rzero.c -- connectivity of R(G) and of R°(G) = R(G) minus all backbite edges
 * joining two NON-cyclic Hamiltonian paths.  (R° connected => H_G 3-switch irreducible.)
 * Paths are stored as edge-set keys (path and reversal identified).
 * Output per graph (only if R° disconnected, or -v): g6, #paths, cR, cR0.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define NMAX 12
typedef unsigned __int128 hk_t;
static int n; static uint32_t adj[NMAX]; static hk_t em[NMAX][NMAX];
static inline uint64_t hashkey(hk_t k) { uint64_t x = (uint64_t)k ^ ((uint64_t)(k >> 64) * 0x9E3779B97F4A7C15ULL); x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }
static uint8_t *seqs; static hk_t *keys; static uint8_t *cyc; static size_t np, cap;
static uint32_t *htab; static size_t hmask;
static uint8_t path[NMAX];
static void addp(void) {
    if (np == cap) { cap = cap ? 2 * cap : 4096; seqs = realloc(seqs, cap * NMAX); keys = realloc(keys, cap * sizeof(hk_t)); cyc = realloc(cyc, cap); }
    memcpy(seqs + np * NMAX, path, n);
    hk_t k = 0; for (int i = 0; i + 1 < n; i++) k |= em[path[i]][path[i + 1]];
    keys[np] = k; cyc[np] = (adj[path[0]] >> path[n - 1]) & 1; np++;
}
static void dfs(int d, uint32_t vis) {
    if (d == n) { if (path[0] < path[n - 1]) addp(); return; }
    uint32_t c = adj[path[d - 1]] & ~vis;
    while (c) { int v = __builtin_ctz(c); c &= c - 1; path[d] = v; dfs(d + 1, vis | (1u << v)); }
}
static int64_t lookup(hk_t k) { size_t h = hashkey(k) & hmask; while (htab[h]) { uint32_t i = htab[h] - 1; if (keys[i] == k) return i; h = (h + 1) & hmask; } return -1; }
static uint32_t *par1, *par2; static size_t nc1, nc2;
static uint32_t fnd(uint32_t *p, uint32_t x) { while (p[x] != x) { p[x] = p[p[x]]; x = p[x]; } return x; }
static void uni(uint32_t *p, size_t *nc, uint32_t a, uint32_t b) { a = fnd(p, a); b = fnd(p, b); if (a == b) return; if (a < b) p[b] = a; else p[a] = b; (*nc)--; }
int main(int argc, char **argv) {
    int verbose = argc > 1 && !strcmp(argv[1], "-v");
    char line[256]; int lastn = -1; long long ng = 0, bad0 = 0, badR = 0;
    while (fgets(line, sizeof line, stdin)) {
        size_t L = strlen(line); while (L && (line[L - 1] == '\n' || line[L - 1] == '\r')) line[--L] = 0;
        if (!L || line[0] == '>') continue;
        n = line[0] - 63; memset(adj, 0, sizeof adj);
        const char *p = line + 1; int val = 0, nb = 0;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) { if (!nb) { val = *p++ - 63; nb = 6; } nb--; if (val >> nb & 1) { adj[i] |= 1u << j; adj[j] |= 1u << i; } }
        if (n != lastn) { int e = 0; for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { hk_t one = 1; em[i][j] = em[j][i] = one << e; e++; } lastn = n; }
        ng++; np = 0;
        for (int s = 0; s < n; s++) { path[0] = s; dfs(1, 1u << s); }
        size_t hs = 1; while (hs < 2 * np + 16) hs <<= 1;
        htab = realloc(htab, hs * 4); memset(htab, 0, hs * 4); hmask = hs - 1;
        for (size_t i = 0; i < np; i++) { size_t h = hashkey(keys[i]) & hmask; while (htab[h]) h = (h + 1) & hmask; htab[h] = (uint32_t)(i + 1); }
        par1 = realloc(par1, np * 4); par2 = realloc(par2, np * 4);
        for (size_t i = 0; i < np; i++) par1[i] = par2[i] = (uint32_t)i;
        nc1 = nc2 = np;
        for (size_t i = 0; i < np; i++) {
            const uint8_t *q0 = seqs + i * NMAX;
            for (int end = 0; end < 2; end++) {
                uint8_t q[NMAX];
                if (!end) memcpy(q, q0, n); else for (int s = 0; s < n; s++) q[s] = q0[n - 1 - s];
                for (int k = 2; k < n; k++) {
                    if (!(adj[q[0]] >> q[k] & 1)) continue;
                    hk_t nk = keys[i] ^ em[q[k - 1]][q[k]] ^ em[q[0]][q[k]];
                    int64_t j = lookup(nk);
                    if (j < 0) { fprintf(stderr, "bug\n"); return 2; }
                    uni(par1, &nc1, (uint32_t)i, (uint32_t)j);
                    if (cyc[i] || cyc[j]) uni(par2, &nc2, (uint32_t)i, (uint32_t)j);
                }
            }
        }
        if (nc1 > 1) badR++;
        if (nc2 > 1) bad0++;
        if (verbose || nc2 > 1) { printf("%s paths=%zu cR=%zu cR0=%zu\n", line, np, nc1, nc2); fflush(stdout); }
    }
    printf("SUMMARY graphs=%lld Rdisc=%lld R0disc=%lld\n", ng, badR, bad0);
    return 0;
}
