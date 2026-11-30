# keep graphs (graph6 on stdin) with sigma_2 >= n - 1 + SHIFT, i.e. d(u)+d(v) >= n-1+SHIFT for all non-adjacent u != v
import sys
SHIFT = int(sys.argv[1]) if len(sys.argv) > 1 else 0
for line in sys.stdin:
    g = line.strip()
    if not g: continue
    n = ord(g[0]) - 63
    bits = []
    for ch in g[1:]:
        v = ord(ch) - 63
        bits.extend((v >> (5 - i)) & 1 for i in range(6))
    adj = [[False] * n for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: adj[i][j] = adj[j][i] = True
            k += 1
    deg = [sum(r) for r in adj]
    if all(adj[u][v] or deg[u] + deg[v] >= n - 1 + SHIFT for u in range(n) for v in range(u + 1, n)):
        print(g)
