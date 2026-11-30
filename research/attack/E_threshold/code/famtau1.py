#!/usr/bin/env python3
# famtau1.py s h mode: tau=1 family.  S = K_s, Z = s-1 independent vertices complete to S, H = connected
# graph on h vertices WITHOUT a Hamiltonian path but with a cover by 2 vertex-disjoint paths.
# mode "full": S complete to H.  mode "min": every H-vertex v gets exactly max(0, s-d_H(v)) S-neighbours
# (all choices, deduplicate later with labelg).  n = 2s-1+h, delta = s (Z vertices).
import sys, itertools, subprocess
import networkx as nx
s, h, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
def traceable(H):
    n = H.number_of_nodes()
    for p in itertools.permutations(range(n)):
        if all(H.has_edge(p[i], p[i+1]) for i in range(n-1)): return True
    return False
def cover2(H):
    n = H.number_of_nodes()
    for p in itertools.permutations(range(n)):
        bad = sum(1 for i in range(n-1) if not H.has_edge(p[i], p[i+1]))
        if bad <= 1: return True
    return False
Hs = subprocess.run(['geng', '-q', '-c', str(h)], capture_output=True, text=True).stdout.split()
for hs in Hs:
    H = nx.from_graph6_bytes(hs.encode())
    if traceable(H) or not cover2(H): continue
    S = list(range(s)); Z = list(range(s, 2*s-1)); off = 2*s-1
    opts = []
    for v in range(h):
        need = max(0, s - H.degree(v))
        if mode == 'full': opts.append([tuple(S)])
        else: opts.append(list(itertools.combinations(S, need)))
    for att in itertools.product(*opts):
        G = nx.Graph(); G.add_nodes_from(range(off+h))
        for i in S:
            for j in S:
                if i < j: G.add_edge(i, j)
            for z in Z: G.add_edge(i, z)
        for u, v in H.edges(): G.add_edge(off+u, off+v)
        for v in range(h):
            for x in att[v]: G.add_edge(off+v, x)
        if min(dict(G.degree()).values()) < s: continue
        print(nx.to_graph6_bytes(G, header=False).decode().strip(), f"H={hs},s={s},{mode}")
