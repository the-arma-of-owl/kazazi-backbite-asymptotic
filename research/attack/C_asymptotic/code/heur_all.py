#!/usr/bin/env python3
"""Robust (BL-star) check for all graphs from stdin (g6): heuristic schedules with margin rule
2w(N(j)) >= |w|+2 (bl_heur.run), first successful centre per graph; prints graphs with no centre found."""
import sys, random
import networkx as nx
import bl_heur
rng = random.Random(7); tot = 0; bad = []
for line in sys.stdin:
    g = line.strip()
    if not g: continue
    G = nx.from_graph6_bytes(g.encode()); n = G.number_of_nodes(); adj = [sorted(G[i]) for i in range(n)]
    bl_heur.adjset = [set(a) for a in adj]; tot += 1; found = None
    order = sorted(range(n), key=lambda c: -len(adj[c]))
    for c in order:
        for A in (1, 2, 3, 4):
            ok = False
            for rep in range(8):
                if bl_heur.run(adj, n, c, A, rng, 60 * n, 0.15 if rep else 0.0): ok = True; break
            if ok: found = (c, A); break
        if found: break
    if not found: bad.append(g); print("NOCENTRE", g, flush=True)
print(f"graphs={tot} without_found_centre={len(bad)}")
