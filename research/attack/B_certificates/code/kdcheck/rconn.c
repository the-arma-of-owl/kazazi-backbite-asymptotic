/* Independent brute-force check of KD for small odd m: for every graph H (graph6 on stdin),
   build R(H) = unoriented Hamiltonian paths, edges = backbites at either end, and test connectivity.
   Prints a summary line; prints graphs with disconnected R(H) (or with no Hamiltonian path). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 12
static int n; static unsigned adj[MAXN];
static unsigned long long *paths; static size_t np, cap;
static int cur[MAXN];
static unsigned long long enc(const int *p) { unsigned long long k = 0; for (int i = 0; i < n; i++) k = k * 16 + p[i]; return k; }
static unsigned long long canon(const int *p) {   /* unoriented: min of the two orientations */
    int q[MAXN]; for (int i = 0; i < n; i++) q[i] = p[n-1-i];
    unsigned long long a = enc(p), b = enc(q); return a < b ? a : b; }
static void dfs(int d, unsigned used) {
    if (d == n) { if (cur[0] < cur[n-1]) { if (np == cap) { cap = cap ? 2*cap : 1024; paths = realloc(paths, cap*8); } paths[np++] = enc(cur); } return; }
    unsigned cand = d == 0 ? (1u<<n)-1 : adj[cur[d-1]];
    cand &= ~used;
    while (cand) { int v = __builtin_ctz(cand); cand &= cand-1; cur[d] = v; dfs(d+1, used | (1u<<v)); }
}
static int cmpu(const void *a, const void *b) { unsigned long long x = *(const unsigned long long*)a, y = *(const unsigned long long*)b; return x < y ? -1 : x > y; }
static long find(unsigned long long k) { long lo = 0, hi = (long)np - 1; while (lo <= hi) { long mid = (lo+hi)/2; if (paths[mid] == k) return mid; if (paths[mid] < k) lo = mid+1; else hi = mid-1; } return -1; }
static void dec(unsigned long long k, int *p) { for (int i = n-1; i >= 0; i--) { p[i] = k & 15; k >>= 4; } }
int main(void) {
    char line[256]; long ngraphs = 0, nbad = 0, nnoham = 0; int *queue = NULL; char *seen = NULL;
    while (fgets(line, sizeof line, stdin)) {
        int len = strlen(line); while (len && (line[len-1] == '\n' || line[len-1] == '\r')) line[--len] = 0;
        if (!len) continue;
        n = line[0] - 63; memset(adj, 0, sizeof adj);
        int bit = 0;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
            int byte = 1 + bit / 6, off = 5 - bit % 6;
            if ((line[byte] - 63) >> off & 1) { adj[i] |= 1u<<j; adj[j] |= 1u<<i; }
            bit++; }
        ngraphs++; np = 0; dfs(0, 0);
        if (np == 0) { nnoham++; printf("NOHAM %s\n", line); continue; }
        qsort(paths, np, 8, cmpu);
        queue = realloc(queue, np * sizeof(int)); seen = realloc(seen, np); memset(seen, 0, np);
        long qh = 0, qt = 0; queue[qt++] = 0; seen[0] = 1;
        while (qh < qt) {
            int p[MAXN], q[MAXN]; dec(paths[queue[qh++]], p);
            for (int side = 0; side < 2; side++) {
                int w[MAXN]; for (int i = 0; i < n; i++) w[i] = side ? p[n-1-i] : p[i];
                for (int k = 2; k < n; k++) if (adj[w[0]] >> w[k] & 1) {     /* w_1 ~ w_{k+1} (0-based k) */
                    int t = 0; for (int i = k-1; i >= 0; i--) q[t++] = w[i]; for (int i = k; i < n; i++) q[t++] = w[i];
                    long id = find(canon(q));
                    if (id < 0) { fprintf(stderr, "lookup failed\n"); return 2; }
                    if (!seen[id]) { seen[id] = 1; queue[qt++] = id; } }
            }
        }
        if (qt != (long)np) { nbad++; printf("DISCONNECTED %s paths=%zu reached=%ld\n", line, np, qt); }
    }
    printf("SUMMARY graphs=%ld disconnected=%ld no_ham_path=%ld\n", ngraphs, nbad, nnoham);
    return 0;
}
