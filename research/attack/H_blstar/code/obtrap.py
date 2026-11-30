#!/usr/bin/env python3
"""Compare BFS results (wbfs log lines) with the OB-trap criterion.
Centre a is OB-trapped iff the greatest C subset of V minus N[a] such that every k in C has N(k) minus C
independent, is nonempty.  (Then T = {w(C)=0} cap {w(N(k)-C) <= |w|/2, k in C} is forward invariant and contains
the star at a.)  Reads wbfs output lines from stdin."""
import sys
import networkx as nx

def ob_core(G, a):
    h = G.number_of_nodes(); C = set(range(h)) - set(G[a]) - {a}
    changed = True
    while changed:
        changed = False
        for k in list(C):
            X = [v for v in G[k] if v not in C]
            if any(G.has_edge(x, y) for i, x in enumerate(X) for y in X[i + 1:]):
                C.discard(k); changed = True
    return C

agree = disagree = 0
for line in sys.stdin:
    if '|' not in line: continue
    head, res, tail = line.split('|')
    parts = head.split(); g6 = parts[0]; m = list(map(int, parts[1:]))
    G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes()
    toks = res.split()
    bfs_ok = {}
    for t in toks:
        a, v = t.split(':'); bfs_ok[int(a)] = (v not in ('-', 'FULL'))
    for a in range(h):
        C = ob_core(G, a)
        trapped = len(C) > 0
        if trapped == (not bfs_ok[a]): agree += 1
        else:
            disagree += 1
            print('DISAGREE', g6, m, 'centre', a, 'bfs_ok', bfs_ok[a], 'OBcore', sorted(C), 'edges', sorted(G.edges()))
print('agree', agree, 'disagree', disagree)
