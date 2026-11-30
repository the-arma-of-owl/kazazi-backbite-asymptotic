#!/usr/bin/env python3
# anchgen.py: for connected graphs X on k vertices and anchors b such that every vertex other than b
# has degree >= d, output X^b = X + pendant vertex at b (R(X^b) ~ R_b(X)).
# Usage: anchgen.py k d  -> lines "graph6_of_X^b  X=<g6>,b=<b>"
import sys, subprocess
import networkx as nx
k, d = int(sys.argv[1]), int(sys.argv[2])
for x in subprocess.run(['geng', '-q', '-c', str(k)], capture_output=True, text=True).stdout.split():
    X = nx.from_graph6_bytes(x.encode())
    low = [v for v in X if X.degree(v) < d]
    cands = low if len(low) == 1 else (list(X.nodes()) if not low else [])
    seen = set()
    for b in cands:
        Y = X.copy(); Y.add_edge(b, k)
        g6 = nx.to_graph6_bytes(Y, header=False).decode().strip()
        print(g6, f"X={x},b={b}")
