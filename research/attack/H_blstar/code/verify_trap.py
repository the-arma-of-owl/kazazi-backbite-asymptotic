#!/usr/bin/env python3
"""Exact verification of polyhedral trap certificates for the weighted (BL-star) dynamics.

Instance: graph H on [h] (graph6), part sizes m (the blow-up F = H(m), parts independent).
State: part weights w >= 0.  Margin m_j(w) = 2 w(N(j)) - |w|.  Part j may be fed only while m_j(w) > 0
(continuous rule; the robust/strict integer rules are special cases).
A trap is T = {w >= 0 : <c_l, w> <= 0 for all l} given by integer rows c_l.  We check, with EXACT rational LPs
(fractions, simple dense simplex via sympy-free Fourier...; here we use scipy for search and then an exact
re-check by solving the LP with fractions through 'exactlp' below):
 (1) the star base at centre a lies in T;
 (2) invariance: for each row l and each part j with c_{l,j} > 0:  max{ m_j(w) : w in T, <c_l,w> = 0, |w| = 1 } <= 0;
 (3) no typical state: max{ t : m_k(w) >= t for all k, w in T, |w| = 1 } <= 0.
Rows may also be given as 'margin' rows: a vector d meaning sum_k d_k m_k(w) <= 0 (converted to w-coords via M).
"""
import sys
from fractions import Fraction as Fr
import numpy as np
import networkx as nx
from scipy.optimize import linprog

def exact_lp_max(obj, A_ub, b_ub, A_eq, b_eq, n):
    """max obj.x s.t. A_ub x <= b_ub, A_eq x = b_eq, x >= 0, solved by scipy, then certified exactly by
    LP duality with rational rounding of the dual (returns an exact upper bound if certification works)."""
    res = linprog(-np.array(obj, float), A_ub=np.array(A_ub, float) if A_ub else None, b_ub=b_ub if A_ub else None,
                  A_eq=np.array(A_eq, float), b_eq=b_eq, bounds=[(0, None)] * n, method='highs')
    if res.status == 2: return None, 'infeasible'
    val = -res.fun
    # dual certificate: y_ub >= 0, y_eq free with A_ub^T y_ub + A_eq^T y_eq >= obj ; bound = b_ub.y_ub + b_eq.y_eq
    yu = -res.ineqlin.marginals if A_ub else np.zeros(0)
    ye = -res.eqlin.marginals
    def rat(v): return [Fr(x).limit_denominator(10**6) for x in v]
    yu_r = [max(Fr(0), x) for x in rat(yu)]; ye_r = rat(ye)
    ok = True
    for i in range(n):
        s = sum(Fr(A_ub[k][i]) * yu_r[k] for k in range(len(A_ub))) + sum(Fr(A_eq[k][i]) * ye_r[k] for k in range(len(A_eq)))
        if s < Fr(obj[i]): ok = False; break
    bound = sum(Fr(b_ub[k]) * yu_r[k] for k in range(len(A_ub))) + sum(Fr(b_eq[k]) * ye_r[k] for k in range(len(A_eq)))
    return (bound if ok else None), val

def setup(g6, m):
    G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes()
    A = [[1 if G.has_edge(i, j) else 0 for j in range(h)] for i in range(h)]
    M = [[2 * A[i][j] - 1 for j in range(h)] for i in range(h)]
    return G, h, A, M

def star(A, m, a):
    h = len(m); w = [0] * h
    for b in range(h):
        if A[a][b]: w[b] = m[b]; w[a] += m[b]
    return w

def margins(M, w): return [sum(M[k][j] * w[j] for j in range(len(w))) for k in range(len(w))]

def verify(g6, m, centres, rows_w, rows_m, name=''):
    G, h, A, M = setup(g6, m)
    rows = [list(r) for r in rows_w] + [[sum(d[k] * M[k][j] for k in range(h)) for j in range(h)] for d in rows_m]
    ok_all = True
    # (1)
    for a in centres:
        w0 = star(A, m, a)
        vals = [sum(r[j] * w0[j] for j in range(h)) for r in rows]
        if any(v > 0 for v in vals): print(f'  [{name}] star at {a} NOT in T: {vals}'); ok_all = False
    # (2)
    for l, r in enumerate(rows):
        for j in range(h):
            if r[j] <= 0: continue
            A_ub = [rr for ll, rr in enumerate(rows) if ll != l]; b_ub = [0] * len(A_ub)
            A_eq = [r, [1] * h]; b_eq = [0, 1]
            bound, val = exact_lp_max(M[j], A_ub, b_ub, A_eq, b_eq, h)
            if val == 'infeasible': continue
            if bound is None or bound > 0:
                print(f'  [{name}] face {l} part {j}: max margin {val} (certified bound {bound}) -> NOT invariant'); ok_all = False
    # (3) max t: M w - t*1 >= 0  -> variables w (h) and t split t = tp - tn
    n = h + 2
    A_ub = [list(r) + [0, 0] for r in rows] + [[-M[k][j] for j in range(h)] + [1, -1] for k in range(h)]
    b_ub = [0] * len(A_ub)
    A_eq = [[1] * h + [0, 0]]; b_eq = [1]
    bound, val = exact_lp_max([0] * h + [1, -1], A_ub, b_ub, A_eq, b_eq, n)
    if bound is None or bound > 0:
        print(f'  [{name}] typical state possible in T? max min margin = {val}, bound {bound}'); ok_all = False
    print(f'[{name}] centres {centres}:', 'TRAP VERIFIED' if ok_all else 'FAILED')
    return ok_all

if __name__ == '__main__':
    g6 = 'FCurW'; m = [2, 1, 1, 2, 5, 5, 7]
    E = lambda i: [1 if j == i else 0 for j in range(7)]
    def half(X):  # w(X) - |w|/2 <= 0  ->  2 w(X) - |w| <= 0
        return [2 * (1 if j in X else 0) - 1 for j in range(7)]
    allok = True
    allok &= verify(g6, m, [1, 2, 6], [E(0), E(3), half({4, 5})], [], 'OB C={0,3}')
    allok &= verify(g6, m, [0, 3], [E(1), E(2), E(6), half({4, 5})], [], 'OB C={1,2,6}')
    d1 = [0] * 7; d1[2] = 1; d1[5] = 1
    d2 = [0] * 7; d2[2] = 1; d2[6] = 1
    allok &= verify(g6, m, [4], [E(2)], [d1, d2], 'pair k=2 (5,6)')
    d3 = [0] * 7; d3[1] = 1; d3[4] = 1
    d4 = [0] * 7; d4[1] = 1; d4[6] = 1
    allok &= verify(g6, m, [5], [E(1)], [d3, d4], 'pair k=1 (4,6)')
    G, h, A, M = setup(g6, m)
    print('degrees in F:', [sum(m[b] for b in range(7) if A[a][b]) for a in range(7)], 'r =', sum(m))
    print('ALL CENTRES TRAPPED:', allok)

def verify_start(g6, m, w0, rows_w, name=''):
    """verify() with an explicit start vector w0 instead of star centres; rows may be fractional."""
    from fractions import Fraction
    irows = []
    for r in rows_w:
        fr = [Fraction(x).limit_denominator(1000) for x in r]
        den = 1
        for f in fr: den = den * f.denominator // np.gcd(den, f.denominator)
        irows.append([int(f * den) for f in fr])
    G, h, A, M = setup(g6, m)
    if any(sum(r[j] * w0[j] for j in range(h)) > 0 for r in irows):
        print(f'  [{name}] start NOT in T'); return False
    # reuse verify() checks (2),(3) by passing no centres
    return verify(g6, m, [], irows, [], name)
