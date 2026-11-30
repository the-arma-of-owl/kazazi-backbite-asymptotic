#!/usr/bin/env python3
"""For given g6 graphs: which star centres succeed (region-level BFS, strict majority, no loops)?"""
import sys
from collections import deque
import networkx as nx
def bfs(adj, n, seed, WMAX):
    start = tuple(seed); seen = {start}; dq = deque([start])
    while dq:
        w = dq.popleft(); tot = sum(w)
        add = [2 * sum(w[j] for j in adj[i]) > tot for i in range(n)]
        if all(add): return True
        if tot >= WMAX: continue
        for i in range(n):
            if add[i]:
                v = list(w); v[i] += 1; v = tuple(v)
                if v not in seen: seen.add(v); dq.append(v)
    return False
for g in sys.argv[1:]:
    G = nx.from_graph6_bytes(g.encode()); n = G.number_of_nodes(); adj = [sorted(G[i]) for i in range(n)]
    res = []
    for c in range(n):
        seed = [0] * n; seed[c] = len(adj[c])
        for j in adj[c]: seed[j] = 1
        res.append(bfs(adj, n, seed, 40))
    alpha_sets = [sorted(s) for s in nx.find_cliques(nx.complement(G)) if len(s) >= 3]
    print(g, 'ok centres:', [c for c in range(n) if res[c]], 'fail:', [c for c in range(n) if not res[c]], 'indep sets>=3:', alpha_sets[:6])
