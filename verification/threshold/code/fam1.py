#!/usr/bin/env python3
# fam1.py: padded families.  Pad(H; m, k, sclique): S (m vertices) complete to Z (k vertices, independent)
# and to V(H); optional clique on S.  Kazazi's A_m(H) is k=m, sclique=0.
# Prints graph6 + tag for every connected H on h vertices (from geng), for given m,k.
# usage: fam1.py h m k sclique   (reads nothing; calls geng)
import sys, subprocess
import networkx as nx

h, m, k, sc = map(int, sys.argv[1:5])
Hs = subprocess.run(['geng', '-q', '-c', str(h)], capture_output=True, text=True).stdout.split()
for hs in Hs:
    H = nx.from_graph6_bytes(hs.encode())
    G = nx.Graph()
    S = [('s', i) for i in range(m)]; Z = [('z', i) for i in range(k)]
    G.add_nodes_from(S + Z + [('h', v) for v in H.nodes()])
    for u, v in H.edges(): G.add_edge(('h', u), ('h', v))
    for s in S:
        for z in Z: G.add_edge(s, z)
        for v in H.nodes(): G.add_edge(s, ('h', v))
    if sc:
        for i in range(m):
            for j in range(i+1, m): G.add_edge(S[i], S[j])
    G = nx.convert_node_labels_to_integers(G, ordering='sorted')
    g6 = nx.to_graph6_bytes(G, header=False).decode().strip()
    print(g6, f"H={hs},m={m},k={k},sc={sc}")
