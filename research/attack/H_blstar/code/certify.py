#!/usr/bin/env python3
"""Certify that EVERY star centre of a weighted instance (H, m) is trapped, using
 - OB traps  T = {w_C = 0} cap {2 w(X_k) - |w| <= 0 : k in C},  C = OB-core C*(a), X_k = N(k) minus C;
 - pair traps T = {w_k = 0, m_k + m_p <= 0, m_k + m_q <= 0} for pair structures (k;p,q).
Each trap is verified by exact LP certificates (verify_trap.verify).  Usage: certify.py g6 m0,m1,...  [more pairs]"""
import sys
import networkx as nx
import verify_trap as V

def ob_core(G, a):
    h = G.number_of_nodes(); C = set(range(h)) - set(G[a]) - {a}
    ch = True
    while ch:
        ch = False
        for k in list(C):
            X = [v for v in G[k] if v not in C]
            if any(G.has_edge(x, y) for i, x in enumerate(X) for y in X[i + 1:]): C.discard(k); ch = True
    return C

def pair_structs(G):
    h = G.number_of_nodes(); out = []
    for k in range(h):
        if G.degree(k) != 2: continue
        p, q = sorted(G[k])
        if not G.has_edge(p, q): continue
        if all(j == k or (G.has_edge(j, p) + G.has_edge(j, q)) == 1 for j in range(h)): out.append((k, p, q))
    return out

def certify(g6, m, verbose=True):
    G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes()
    E = lambda i: [1 if j == i else 0 for j in range(h)]
    pairs = pair_structs(G); ok_all = True; how = {}
    for a in range(h):
        C = ob_core(G, a); done = False
        if C:
            rows = [E(k) for k in sorted(C)]
            for k in sorted(C):
                X = set(G[k]) - C
                rows.append([2 * (1 if j in X else 0) - 1 for j in range(h)])
            if V.verify(g6, m, [a], rows, [], f'OB C={sorted(C)}'): done = True; how[a] = ('OB', sorted(C))
        if not done:
            for (k, p, q) in pairs:
                if k == a or G.has_edge(a, k): continue
                d1 = [0] * h; d1[k] += 1; d1[p] += 1
                d2 = [0] * h; d2[k] += 1; d2[q] += 1
                if V.verify(g6, m, [a], [E(k)], [d1, d2], f'pair {(k, p, q)}'): done = True; how[a] = ('pair', (k, p, q)); break
        if not done: ok_all = False; how[a] = None
    r = sum(m); degs = [sum(m[b] for b in G[a]) for a in range(h)]
    print(g6, m, 'r =', r, 'min deg =', min(degs), 'slack 2*mindeg - r =', 2 * min(degs) - r,
          'eps =', (min(degs) / r) - 0.5, '| ALL TRAPPED' if ok_all else '| NOT all trapped', how)
    return ok_all

if __name__ == '__main__':
    certify(sys.argv[1], list(map(int, sys.argv[2].split(','))))
