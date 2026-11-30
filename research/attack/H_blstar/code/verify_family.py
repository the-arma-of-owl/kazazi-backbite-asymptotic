#!/usr/bin/env python3
"""Certify the counterexample family F_s to (BL-star), s = 2..S.
F_s (unweighted, as a weighted pattern): parts K_1..K_s (size 2 each, mutually complete), P, Q (3s-1 each),
Z (5s-3), k1, k2 (s-1 each).  Edges between parts: K_l-K_l' (l != l'), K-P, K-Q, Z-P, Z-Q, k1-Z, k1-P, k2-Z, k2-Q.
Checks: regular of degree 8s-4 on 15s-7 vertices; every star centre trapped (exact LP certificates)."""
import sys, io, contextlib
import networkx as nx
import family, certify

S = int(sys.argv[1]) if len(sys.argv) > 1 else 10
for s in range(2, S + 1):
    G = family.build(s); g6 = nx.to_graph6_bytes(G, header=False).decode().strip()
    m = [2] * s + [3 * s - 1] * 2 + [5 * s - 3] + [s - 1] * 2
    r = sum(m); degs = sorted(set(sum(m[b] for b in G[a]) for a in G))
    f = io.StringIO()
    with contextlib.redirect_stdout(f): ok = certify.certify(g6, m)
    print(f's={s}: r={r} (15s-7={15*s-7}) degrees={degs} (8s-4={8*s-4}) delta/r-1/2={degs[0]/r-0.5:.6f} '
          f'= (s-1)/(30s-14)={(s-1)/(30*s-14):.6f}  all centres trapped: {ok}', flush=True)
