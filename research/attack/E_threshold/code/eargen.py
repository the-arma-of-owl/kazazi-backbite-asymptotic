#!/usr/bin/env python3
# eargen.py c k r [maxn]: core K_c plus k "ears"; each ear is a clique K_r whose vertices are all adjacent
# to the two ends of a core pair {x,y} (pairs may repeat).  Outputs graph6 of all multisets of k pairs
# (not deduplicated; pipe through labelg | sort -u).  Ear vertices have degree r+1.
import sys, itertools
import networkx as nx
c, k, r = map(int, sys.argv[1:4])
pairs = list(itertools.combinations(range(c), 2))
for combo in itertools.combinations_with_replacement(range(len(pairs)), k):
    G = nx.complete_graph(c); v = c
    for pi in combo:
        x, y = pairs[pi]; ear = list(range(v, v + r)); v += r
        for i in range(r):
            for j in range(i+1, r): G.add_edge(ear[i], ear[j])
            G.add_edge(ear[i], x); G.add_edge(ear[i], y)
    print(nx.to_graph6_bytes(G, header=False).decode().strip())
