#!/usr/bin/env python3
import sys, random
import networkx as nx
sys.argv_saved = sys.argv
import bl_heur
rng = random.Random(1)
for g in sys.argv_saved[1:]:
    G = nx.from_graph6_bytes(g.encode()); n = G.number_of_nodes(); adj = [sorted(G[i]) for i in range(n)]
    bl_heur.adjset = [set(a) for a in adj]
    ok = []
    for c in range(n):
        f = False
        for A in (1, 2, 3, 4):
            for rep in range(10):
                if bl_heur.run(adj, n, c, A, rng, 60 * n, 0.15 if rep else 0.0): f = True; break
            if f: break
        if f: ok.append(c)
    print(g, 'centres found:', ok, 'one-segment LP t:', [round(__import__("star_lp").best_t(G, i), 3) for i in range(n)])
