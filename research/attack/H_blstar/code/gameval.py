#!/usr/bin/env python3
"""For graphs (graph6, first token per line) compute the game value v(H) = max_mu min_v mu(N(v)).
Print those with value > 1/2 + tol (they would be counterexamples if all centres are OB-trapped)."""
import sys
import numpy as np
import networkx as nx
from scipy.optimize import linprog

def value(G):
    n = G.number_of_nodes(); A = nx.to_numpy_array(G, nodelist=range(n))
    c = np.zeros(n + 1); c[-1] = -1
    Aub = np.hstack([-A, np.ones((n, 1))]); bub = np.zeros(n)
    Aeq = np.r_[np.ones(n), 0][None, :]
    res = linprog(c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=[1], bounds=[(0, None)] * n + [(None, None)], method='highs')
    return -res.fun, res.x[:n]

best = 0; cnt = 0; over = 0
for line in sys.stdin:
    t = line.split()
    if not t: continue
    G = nx.from_graph6_bytes(t[0].encode()); v, mu = value(G); cnt += 1
    best = max(best, v)
    if v > 0.5 + 1e-9:
        over += 1; print('OVER', t[0], round(v, 6), np.round(mu, 4).tolist(), sorted(G.edges()))
print(f'graphs={cnt} max_value={best:.6f} over_half={over}')
