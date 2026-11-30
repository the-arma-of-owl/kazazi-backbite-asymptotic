#!/usr/bin/env python3
# earscale.py c k r1 r2 ... : for every multiset of k core pairs (core K_c), build the ear graph for each
# ear size r in the list; print "pattern r graph6" lines (deduplicated by pattern up to relabelling of the
# core is NOT done; use labelg on graph6 if needed).
import sys, itertools
import networkx as nx
c, k = int(sys.argv[1]), int(sys.argv[2]); rs = list(map(int, sys.argv[3:]))
pairs = list(itertools.combinations(range(c), 2))
seen = set()
for combo in itertools.combinations_with_replacement(range(len(pairs)), k):
    pat = [pairs[i] for i in combo]
    # canonical key of the pattern under core permutations (brute force, c<=7)
    key = min(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in pat)) for p in itertools.permutations(range(c)))
    if key in seen: continue
    seen.add(key)
    for r in rs:
        G = nx.complete_graph(c); v = c
        for x, y in pat:
            ear = list(range(v, v + r)); v += r
            for i in range(r):
                for j in range(i+1, r): G.add_edge(ear[i], ear[j])
                G.add_edge(ear[i], x); G.add_edge(ear[i], y)
        print(nx.to_graph6_bytes(G, header=False).decode().strip(), "pat=" + "/".join(f"{x}{y}" for x, y in key) + f",c={c},r={r}")
