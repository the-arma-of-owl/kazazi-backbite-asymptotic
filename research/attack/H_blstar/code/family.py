#!/usr/bin/env python3
"""The 'hub' counterexample family to (BL-star).
Parts: K_1..K_s (a clique of s parts), P, Q, Z, k1, k2.
Edges: K clique; K complete to P and Q; Z ~ P, Z ~ Q; k1 ~ Z, P; k2 ~ Z, Q.  (P !~ Q, Z !~ K, k's only as listed.)
Weights: K total x (x/s each), P = Q = y, Z = z, k1 = k2 = u.
Maximise eps = min weighted degree - 1/2 by LP, rationalise, build integer sizes, certify all centres trapped."""
import sys
from fractions import Fraction as Fr
import numpy as np
import networkx as nx
from scipy.optimize import linprog
import certify

def build(s):
    G = nx.Graph(); K = list(range(s)); P, Q, Z, k1, k2 = s, s + 1, s + 2, s + 3, s + 4
    G.add_nodes_from(range(s + 5))
    for i in K:
        for j in K:
            if i < j: G.add_edge(i, j)
        G.add_edge(i, P); G.add_edge(i, Q)
    G.add_edges_from([(Z, P), (Z, Q), (k1, Z), (k1, P), (k2, Z), (k2, Q)])
    return G

def optimum(s):
    # variables x,y,z,u,eps ; maximise eps
    c = [0, 0, 0, 0, -1]
    A = [[-(1 - 1 / s), -2, 0, 0, 1], [0, -1, -1, 0, 1], [0, -2, 0, -2, 1], [-1, 0, -1, -1, 1]]
    b = [-0.5] * 4
    res = linprog(c, A_ub=A, b_ub=b, A_eq=[[1, 2, 1, 2, 0]], b_eq=[1], bounds=[(0, None)] * 4 + [(None, None)], method='highs')
    return res.x

if __name__ == '__main__':
    for s in map(int, sys.argv[1:]):
        x, y, z, u, eps = optimum(s)
        # integer sizes: choose denominator D so that x/s, y, z, u are integers multiples
        fr = [Fr(v).limit_denominator(2000) for v in (x / s, y, z, u)]
        D = 1
        for f in fr: D = D * f.denominator // np.gcd(D, f.denominator)
        ms = [int(fr[0] * D)] * s + [int(fr[1] * D)] * 2 + [int(fr[2] * D)] + [int(fr[3] * D)] * 2
        G = build(s); g6 = nx.to_graph6_bytes(G, header=False).decode().strip()
        print(f's={s}: LP eps={eps:.6f} sizes={ms}')
        certify.certify(g6, ms)
