/* orefilter.c: pass through graph6 lines satisfying Ore's condition
 * d(u)+d(v) >= n for all non-adjacent u != v  (option -s: also require NOT Dirac,
 * i.e. min degree < n/2, to isolate the genuinely-Ore graphs). */
#include <stdio.h>
#include <string.h>
#include <stdint.h>
int main(int argc, char **argv) {
    int strict = (argc > 1 && !strcmp(argv[1], "-s"));
    char line[256];
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '>') continue;
        int n = line[0] - 63;
        uint32_t adj[32] = {0};
        const char *p = line + 1; int val = 0, nb = 0;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
            if (!nb) { val = *p++ - 63; nb = 6; }
            nb--;
            if (val >> nb & 1) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
        }
        int deg[32], mind = 99;
        for (int i = 0; i < n; i++) { deg[i] = __builtin_popcount(adj[i]); if (deg[i] < mind) mind = deg[i]; }
        int ok = 1;
        for (int i = 0; i < n && ok; i++) for (int j = i + 1; j < n; j++)
            if (!(adj[i] >> j & 1) && deg[i] + deg[j] < n) { ok = 0; break; }
        if (ok && strict && 2 * mind >= n) ok = 0;
        if (ok) fputs(line, stdout);
    }
    return 0;
}
