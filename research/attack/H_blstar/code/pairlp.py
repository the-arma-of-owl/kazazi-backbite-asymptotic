#!/usr/bin/env python3
"""For trapcover output lines: maximise the degree slack eps over weightings mu subject to every centre being
trapped (OB-trapped centres: weight independent; other centres: choose one candidate pair trap (k;p,q) with
k notin N[a], requiring the star at a to satisfy m_k+m_p <= 0 and m_k+m_q <= 0).  Enumerates the choices."""
import sys, itertools
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from fractions import Fraction

def star_mat(A, a):
    n = len(A); S = np.zeros((n, n))
    for b in range(n):
        if A[a, b]: S[a, b] += 1; S[b, b] += 1
    return S

best_overall = None
for line in sys.stdin:
    t = line.split()
    if not t: continue
    g6 = t[0]; ob = [int(c) for c in t[1].split(':')[1]]
    pairs = [tuple(map(int, s.split('-'))) for s in t[3:]]
    G = nx.from_graph6_bytes(g6.encode()); n = G.number_of_nodes(); A = nx.to_numpy_array(G, nodelist=range(n)); M = 2 * A - 1
    free = [a for a in range(n) if not ob[a]]
    options = []
    for a in free:
        opts = [(k, p, q) for (k, p, q) in pairs if k != a and not A[a, k]]
        options.append(opts)
    best = None
    for choice in itertools.product(*options):
        rows = []; rhs = []
        for v in range(n):
            r = np.zeros(n + 1); r[:n] = -A[v]; r[-1] = 1; rows.append(r); rhs.append(-0.5)
        for a, (k, p, q) in zip(free, choice):
            S = star_mat(A, a)
            for x in (p, q):
                r = np.zeros(n + 1); r[:n] = (M[k] + M[x]) @ S; rows.append(r); rhs.append(0)
        res = linprog(np.r_[np.zeros(n), -1], A_ub=np.array(rows), b_ub=rhs, A_eq=[np.r_[np.ones(n), 0]], b_eq=[1],
                      bounds=[(0, None)] * n + [(None, None)], method='highs')
        if res.status == 0 and (best is None or res.x[-1] > best[0]): best = (res.x[-1], res.x[:n], choice)
    if best:
        eps, mu, choice = best
        fr = [Fraction(x).limit_denominator(500) for x in mu]
        print(g6, 'eps=%.5f' % eps, Fraction(eps).limit_denominator(1000), 'mu=', [str(f) for f in fr], 'pairs used', choice, flush=True)
        if best_overall is None or eps > best_overall[0]: best_overall = (eps, g6)
print('BEST', best_overall)
