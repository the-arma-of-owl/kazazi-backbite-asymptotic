#!/usr/bin/env python3
# classify.py: for graph6 lines (first field), report Hamiltonicity, kappa, and
# tough-deficiency  td = max_S (c(G-S) - |S|)  over nonempty S (|S| <= maxs), plus counts.
import sys, itertools, collections
import networkx as nx

def ham_cycle(G, n):
    adj = [0]*n
    for u, v in G.edges():
        adj[u] |= 1 << v; adj[v] |= 1 << u
    F = (1 << n) - 1
    R = [0]*(1 << n); R[1] = 1
    for m in range(1, F+1, 2):
        e = R[m]
        if not e: continue
        out = F & ~m
        while out:
            u = (out & -out).bit_length()-1; out &= out-1
            if adj[u] & e: R[m | (1 << u)] |= 1 << u
    return (R[F] & adj[0] & ~1) != 0

def td(G, n, maxs):
    best = -99; arg = None
    for k in range(1, maxs+1):
        for S in itertools.combinations(range(n), k):
            H = G.subgraph([v for v in range(n) if v not in S])
            c = nx.number_connected_components(H)
            if c - k > best: best, arg = c - k, S
    return best, arg

maxs = int(sys.argv[1]) if len(sys.argv) > 1 else 5
cnt = collections.Counter()
for line in sys.stdin:
    s = line.split()[0]
    G = nx.from_graph6_bytes(s.encode()); n = G.number_of_nodes()
    h = ham_cycle(G, n); k = nx.node_connectivity(G); t, S = td(G, n, maxs)
    cnt[(('HAM' if h else 'nonham'), 'kappa=%d' % k, 'td=%d' % t)] += 1
    if len(sys.argv) > 2: print(s, 'HAM' if h else 'nonham', k, t, S)
for key, v in sorted(cnt.items()): print(key, v)
