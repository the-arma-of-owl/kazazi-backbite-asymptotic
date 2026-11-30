/*
 * pairdist.c -- exact 3-switch distance between K(Q) and K(Q') (Q' = backbite of Q at
 * Q[0] with target Q[k]) for one instance, by bidirectional BFS with on-the-fly
 * neighbour generation (no global cycle list).  Balls of radius R1 around K(Q) and R2
 * around K(Q') are built; the distance is reported if <= R1+R2, else ">R1+R2".
 * Usage: pairdist g6 Q(comma list) k [R1 R2]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define NM 32
typedef struct { uint64_t w[8]; } hk_t;  /* edge set, up to C(32,2)=496 bits */
static int n; static uint32_t adj[NM];
static int eid[NM][NM];
static inline int A(int u, int v) { return (adj[u] >> v) & 1; }
static inline int kz(const hk_t *k) { for (int i = 0; i < 8; i++) if (k->w[i]) return 0; return 1; }
static inline int keq(const hk_t *a, const hk_t *b) { return memcmp(a, b, sizeof(hk_t)) == 0; }
static inline uint64_t hh(hk_t k) { uint64_t x = 0; for (int i = 0; i < 8; i++) { x ^= k.w[i] + 0x9E3779B97F4A7C15ULL + (x << 6) + (x >> 2); } x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }

/* a set of cycles: keys + sequences, open addressing */
typedef struct { hk_t *key; uint8_t *seq; uint8_t *dist; hk_t *par; size_t cap, cnt; } cset;
static void cs_init(cset *s, size_t cap) { s->cap = cap; s->cnt = 0; s->key = calloc(cap, sizeof(hk_t)); s->seq = malloc(cap * NM); s->dist = malloc(cap); s->par = calloc(cap, sizeof(hk_t)); if (!s->key || !s->seq || !s->dist || !s->par) { fprintf(stderr, "oom\n"); exit(2); } }
static int64_t cs_find(cset *s, hk_t k) { size_t h = hh(k) & (s->cap - 1); while (!kz(&s->key[h])) { if (keq(&s->key[h], &k)) return (int64_t)h; h = (h + 1) & (s->cap - 1); } return -1; }
static hk_t cur_parent;
static int cs_add(cset *s, hk_t k, const uint8_t *seq, int d) {
    size_t h = hh(k) & (s->cap - 1);
    while (!kz(&s->key[h])) { if (keq(&s->key[h], &k)) return 0; h = (h + 1) & (s->cap - 1); }
    if (s->cnt * 2 > s->cap) { fprintf(stderr, "set full\n"); exit(3); }
    s->key[h] = k; memcpy(s->seq + h * NM, seq, n); s->dist[h] = (uint8_t)d; s->par[h] = cur_parent; s->cnt++; return 1;
}
static hk_t keyof(const uint8_t *c) { hk_t k; memset(&k, 0, sizeof k); for (int i = 0; i < n; i++) { int e = eid[c[i]][c[(i + 1) % n]]; k.w[e >> 6] |= 1ULL << (e & 63); } return k; }

/* enumerate all 2-opt and pure 3-opt neighbours of cycle v; callback with new sequence */
static void neigh(const uint8_t *v, void (*cb)(const uint8_t *)) {
    uint8_t w[NM];
    for (int p0 = 0; p0 < n; p0++) for (int p1 = p0 + 1; p1 < n; p1++) {
        if (!(p1 == p0 + 1 || (p0 == 0 && p1 == n - 1))) {
            if (A(v[p0], v[p1]) && A(v[p0 + 1], v[(p1 + 1) % n])) {
                int t = 0; for (int s = 0; s <= p0; s++) w[t++] = v[s];
                for (int s = p1; s > p0; s--) w[t++] = v[s];
                for (int s = p1 + 1; s < n; s++) w[t++] = v[s];
                cb(w);
            }
        }
        for (int p2 = p1 + 1; p2 < n; p2++) {
            /* segments A = v[p0+1..p1], B = v[p1+1..p2], C = v[p2+1..n-1] v[0..p0] */
            int la = p1 - p0, lb = p2 - p1;
            int a1 = v[p0 + 1], a2 = v[p1], b1 = v[(p1 + 1) % n], b2 = v[p2], c1 = v[(p2 + 1) % n], c2 = v[p0];
            int pat[4][6] = {{c2, a2, a1, b2, b1, c1}, {c2, b1, b2, a1, a2, c1}, {c2, b1, b2, a2, a1, c1}, {c2, b2, b1, a1, a2, c1}};
            for (int q = 0; q < 4; q++) {
                int *e = pat[q];
                if (!(A(e[0], e[1]) && A(e[2], e[3]) && A(e[4], e[5]))) continue;
                int t = 0;
                /* C part */
                for (int s = p2 + 1; s < n; s++) w[t++] = v[s];
                for (int s = 0; s <= p0; s++) w[t++] = v[s];
                if (q == 0) { for (int s = p1; s > p0; s--) w[t++] = v[s]; for (int s = p2; s > p1; s--) w[t++] = v[s]; }
                else if (q == 1) { for (int s = p1 + 1; s <= p2; s++) w[t++] = v[s]; for (int s = p0 + 1; s <= p1; s++) w[t++] = v[s]; }
                else if (q == 2) { for (int s = p1 + 1; s <= p2; s++) w[t++] = v[s]; for (int s = p1; s > p0; s--) w[t++] = v[s]; }
                else { for (int s = p2; s > p1; s--) w[t++] = v[s]; for (int s = p0 + 1; s <= p1; s++) w[t++] = v[s]; }
                (void)la; (void)lb;
                cb(w);
            }
        }
    }
}
static cset *cur_set; static int cur_d; static uint8_t **front_next; static size_t nnext, capnext;
static void cb_add(const uint8_t *w) {
    hk_t k = keyof(w);
    if (cs_add(cur_set, k, w, cur_d)) {
        if (nnext == capnext) { capnext = capnext ? 2 * capnext : 1024; front_next = realloc(front_next, capnext * sizeof(uint8_t *)); }
        uint8_t *c = malloc(NM); memcpy(c, w, n); front_next[nnext++] = c;
    }
}
static int buildK(const uint8_t *q, uint8_t out[][NM]) {
    int m = 0, a = q[0], b = q[n - 1];
    if (A(a, b)) { memcpy(out[m++], q, n); }
    for (int i = 1; i + 2 < n; i++) if (A(a, q[i + 1]) && A(b, q[i])) {
        int t = 0; for (int s = 0; s <= i; s++) out[m][t++] = q[s];
        for (int s = n - 1; s >= i + 1; s--) out[m][t++] = q[s];
        m++;
    }
    return m;
}
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: pairdist g6 Q k [R1 R2]\n"); return 1; }
    const char *g = argv[1]; n = g[0] - 63;
    const char *p = g + 1; int val = 0, nb = 0;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) { if (!nb) { val = *p++ - 63; nb = 6; } nb--; if (val >> nb & 1) { adj[i] |= 1u << j; adj[j] |= 1u << i; } }
    int e = 0; for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { eid[i][j] = eid[j][i] = e++; }
    uint8_t q[NM]; int t = 0; char *tok = strtok(argv[2], ",");
    while (tok) { q[t++] = (uint8_t)atoi(tok); tok = strtok(NULL, ","); }
    int k = atoi(argv[3]); int R1 = argc > 5 ? atoi(argv[4]) : 2, R2 = argc > 5 ? atoi(argv[5]) : 2;
    uint8_t qp[NM]; t = 0; for (int s = k - 1; s >= 0; s--) qp[t++] = q[s]; for (int s = k; s < n; s++) qp[t++] = q[s];
    uint8_t K1[NM + 2][NM], K2[NM + 2][NM];
    int m1 = buildK(q, K1), m2 = buildK(qp, K2);
    cset S1, S2; size_t cap1 = (size_t)1 << (getenv("CAP1") ? atoi(getenv("CAP1")) : 23), cap2 = (size_t)1 << (getenv("CAP2") ? atoi(getenv("CAP2")) : 18); cs_init(&S1, cap1); cs_init(&S2, cap2);
    cset *S[2] = {&S1, &S2}; int R[2] = {R1, R2};
    for (int side = 0; side < 2; side++) {
        int m = side ? m2 : m1; uint8_t (*K)[NM] = side ? K2 : K1;
        uint8_t **front = malloc((m + 1) * sizeof(uint8_t *)); size_t nf = 0;
        memset(&cur_parent, 0, sizeof cur_parent);
        for (int i = 0; i < m; i++) if (cs_add(S[side], keyof(K[i]), K[i], 0)) { front[nf] = malloc(NM); memcpy(front[nf], K[i], n); nf++; }
        for (int d = 1; d <= R[side]; d++) {
            cur_set = S[side]; cur_d = d; front_next = NULL; nnext = capnext = 0;
            for (size_t i = 0; i < nf; i++) { cur_parent = keyof(front[i]); neigh(front[i], cb_add); free(front[i]); }
            free(front); front = front_next; nf = nnext;
        }
        for (size_t i = 0; i < nf; i++) free(front[i]);
        free(front);
    }
    /* distance = min over common keys of d1 + d2 */
    int best = 1000; size_t bh = 0; int64_t bj = -1;
    for (size_t h = 0; h < S1.cap; h++) if (!kz(&S1.key[h])) {
        int64_t j = cs_find(&S2, S1.key[h]);
        if (j >= 0) { int d = S1.dist[h] + S2.dist[j]; if (d < best) { best = d; bh = h; bj = j; } }
    }
    if (getenv("ROUTE") && bj >= 0) {
        /* trace back side 1 */
        hk_t chain[64]; int L = 0; hk_t k = S1.key[bh];
        while (!kz(&k)) { chain[L++] = k; int64_t h = cs_find(&S1, k); k = S1.par[h]; }
        printf("ROUTE:\n");
        for (int i = L - 1; i >= 0; i--) { int64_t h = cs_find(&S1, chain[i]); printf("  "); for (int s = 0; s < n; s++) printf("%d ", S1.seq[h * NM + s]); printf(" [side1 d=%d]\n", S1.dist[h]); }
        k = S2.par[bj];
        while (!kz(&k)) { int64_t h = cs_find(&S2, k); printf("  "); for (int s = 0; s < n; s++) printf("%d ", S2.seq[h * NM + s]); printf(" [side2 d=%d]\n", S2.dist[h]); k = S2.par[h]; }
    }
    printf("n=%d |K(Q)|=%d |K(Q')|=%d ball sizes %zu %zu : ", n, m1, m2, S1.cnt, S2.cnt);
    if (best < 1000) printf("distance=%d\n", best); else printf("distance>%d\n", R1 + R2);
    return 0;
}
