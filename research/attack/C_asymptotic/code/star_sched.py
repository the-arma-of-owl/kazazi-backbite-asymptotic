#!/usr/bin/env python3
"""Print a shortest robust schedule (BFS) from the star base at centre c for graph g6 (margin rule 2w(N)>=|w|+M)."""
import sys
from collections import deque
import networkx as nx
g, c, A, M, WMAX = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
G = nx.from_graph6_bytes(g.encode()); n = G.number_of_nodes(); adj = [sorted(G[i]) for i in range(n)]
w0 = [0] * n; w0[c] = A * len(adj[c])
for j in adj[c]: w0[j] = A
start = tuple(w0); par = {start: None}; dq = deque([start]); goal = None
while dq:
    w = dq.popleft(); tot = sum(w)
    add = [2 * sum(w[j] for j in adj[i]) >= tot + M for i in range(n)]
    if all(add): goal = w; break
    if tot >= WMAX: continue
    for i in range(n):
        if add[i]:
            v = list(w); v[i] += 1; v = tuple(v)
            if v not in par: par[v] = (w, i); dq.append(v)
if goal is None: print("no schedule"); sys.exit()
seq = []; w = goal
while par[w] is not None: w, i = par[w]; seq.append(i)
seq.reverse()
print("graph", g, "edges", sorted(G.edges()))
print("start", start, "goal", goal, "steps", len(seq))
print("fed sequence:", seq)
