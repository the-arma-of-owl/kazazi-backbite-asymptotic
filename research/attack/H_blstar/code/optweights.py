#!/usr/bin/env python3
"""For graphs (graph6 per line on stdin) with game value > 1/2: compute an optimal weighting mu* (max-min mu(N(v)))
plus a few perturbed/alternative optimal weightings, round to integer part sizes (denominator D) keeping the
strict degree condition 2*sum_{b~a} m_b >= r + 1, and print instances 'g6 m_0 ... m_{h-1}'."""
import sys, random
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from fractions import Fraction

def lp(A, extra_obj=None):
    n = A.shape[0]
    c = np.zeros(n + 1); c[-1] = -1
    if extra_obj is not None: c[:n] = extra_obj
    Aub = np.hstack([-A, np.ones((n, 1))]); bub = np.zeros(n)
    Aeq = np.r_[np.ones(n), 0][None, :]
    res = linprog(c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=[1], bounds=[(1e-3, None)] * n + [(None, None)], method='highs')
    return res.x[:n], res.x[-1]

def to_int(mu, A, Dmax=40):
    n = len(mu)
    for D in range(n, Dmax + 1):
        m = [max(1, int(round(x * D))) for x in mu]
        r = sum(m)
        if all(2 * sum(m[b] for b in range(n) if A[a, b]) >= r + 1 for a in range(n)):
            return m
    return None

rng = random.Random(5)
for line in sys.stdin:
    t = line.split()
    if not t: continue
    g6 = t[0]; G = nx.from_graph6_bytes(g6.encode()); n = G.number_of_nodes(); A = nx.to_numpy_array(G, nodelist=range(n))
    mu, v = lp(A)
    if v <= 0.5 + 1e-9: continue
    seen = set()
    for trial in range(6):
        obj = None if trial == 0 else np.array([rng.uniform(-0.02, 0.02) for _ in range(n)]) * (v - 0.5)
        mu2, v2 = lp(A, obj)
        m = to_int(mu2, A)
        if m is None: continue
        key = tuple(m)
        if key in seen: continue
        seen.add(key); print(g6, *m)
