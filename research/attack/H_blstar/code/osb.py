#!/usr/bin/env python3
"""One-segment bipartite criterion (OSB): is there a maximal biclique (I,J) of H such that I u J supports a typical
distribution (q >= 0 on I u J, q(N(k)) > 1/2 for every k)?  If so, the bipartite base on (I,J) reaches a typical
state in ONE segment.  Reports the best LP value max_q min_k q(N(k)) over bicliques (> 1/2 means OSB holds).
Also reports the best star value (one-segment criterion for stars)."""
import sys
import numpy as np
import networkx as nx
from scipy.optimize import linprog

def maximal_pairs(G):
    h = G.number_of_nodes(); N = [set(G[v]) for v in range(h)]; out = set()
    for mask in range(1, 1 << h):
        I = [v for v in range(h) if mask >> v & 1]
        J = set(range(h))
        for v in I: J &= N[v]
        if not J: continue
        I2 = set(range(h))
        for v in J: I2 &= N[v]
        out.add((tuple(sorted(I2)), tuple(sorted(J))))
    return sorted(out)

def span_value(A, S):
    h = A.shape[0]; S = list(S); n = len(S)
    c = np.zeros(n + 1); c[-1] = -1
    Aub = np.hstack([-A[:, S], np.ones((h, 1))]); bub = np.zeros(h)
    res = linprog(c, A_ub=Aub, b_ub=bub, A_eq=[np.r_[np.ones(n), 0]], b_eq=[1], bounds=[(0, None)] * n + [(None, None)], method='highs')
    return -res.fun

if __name__ == '__main__':
    for line in sys.stdin:
        t = line.split()
        if not t: continue
        g6 = t[0]; m = list(map(int, t[1:])); G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes()
        # weighted: replace A by A scaled with part weights -> q is a distribution over parts; q(N(k)) uses part weights directly
        A = nx.to_numpy_array(G, nodelist=range(h))
        best = max((span_value(A, set(I) | set(J)), I, J) for I, J in maximal_pairs(G))
        bstar = max((span_value(A, set(G[a]) | {a}), a) for a in range(h))
        print(g6, m, 'best biclique span value %.4f' % best[0], best[1], best[2], '| best star span value %.4f' % bstar[0], 'at', bstar[1], flush=True)
