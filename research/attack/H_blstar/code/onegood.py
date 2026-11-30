#!/usr/bin/env python3
"""Compare BFS results (wbfs log lines on stdin) with the '1-good' criterion:
centre a is 1-good iff every k not in N[a] has an edge inside N(k) cap N(a)."""
import sys
import networkx as nx

def one_good(G, a):
    Na = set(G[a])
    for k in G:
        if k == a or k in Na: continue
        S = [v for v in G[k] if v in Na]
        if not any(G.has_edge(x, y) for i, x in enumerate(S) for y in S[i + 1:]): return False
    return True

stats = {}
for line in sys.stdin:
    if '|' not in line: continue
    head, res, tail = line.split('|')
    parts = head.split(); g6 = parts[0]; m = list(map(int, parts[1:]))
    G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes()
    bfs = {}
    for t in res.split():
        a, v = t.split(':'); bfs[int(a)] = 'ok' if v not in ('-', 'FULL') else v
    for a in range(h):
        key = (one_good(G, a), bfs[a])
        stats[key] = stats.get(key, 0) + 1
        if key[0] and bfs[a] != 'ok':
            print('ONEGOOD_BUT_FAIL', g6, m, a, bfs[a])
print(stats)
