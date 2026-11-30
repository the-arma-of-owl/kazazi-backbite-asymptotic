#!/usr/bin/env python3
"""Heuristic generation of polyhedral trap certificates by constraint closure.
Start: T = {w_C = 0, m_k <= 0 (k in C)} for a guessed never-fed set C.  Repeat: find a face {psi_l = 0} of T and a
class j that increases psi_l and can be feedable on that face (LP max m_j > 0); add psi_l + lam*m_j <= 0 (if the
start state satisfies it), for lam in a small list.  Stops when T is invariant (then verified exactly by
verify_trap.verify) or when it gives up.  Usage: trapgen.py g6 m0,m1,.. centre C(comma list)"""
import sys, itertools
import numpy as np
import networkx as nx
from scipy.optimize import linprog
import verify_trap as V

def face_max(rows, l, j, M, h):
    A_ub = np.array([r for ll, r in enumerate(rows) if ll != l], float) if len(rows) > 1 else None
    b_ub = np.zeros(len(rows) - 1) if len(rows) > 1 else None
    A_eq = np.array([rows[l], [1] * h], float); b_eq = [0, 1]
    res = linprog(-np.array(M[j], float), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * h, method='highs')
    if res.status != 0: return None
    return -res.fun

def trapgen(g6, m, a, C, maxrows=40, lams=(1, 2, 0.5, 3, 1/3), verbose=False):
    G, h, A, M = V.setup(g6, m)
    w0 = V.star(A, m, a)
    rows = [[1 if j == k else 0 for j in range(h)] for k in C] + [list(M[k]) for k in C]
    def val(r, w): return sum(r[j] * w[j] for j in range(h))
    if any(val(r, w0) > 0 for r in rows): return None
    it = 0
    while it < 400:
        it += 1
        viol = None
        for l, r in enumerate(rows):
            for j in range(h):
                if r[j] <= 0: continue
                v = face_max(rows, l, j, M, h)
                if v is not None and v > 1e-9: viol = (l, j, v); break
            if viol: break
        if viol is None:
            return rows
        l, j, v = viol
        added = False
        for lam in lams:
            nr = [rows[l][k] + lam * M[j][k] for k in range(h)]
            if val(nr, w0) <= 1e-12 and nr not in rows:
                rows.append(nr); added = True
                if verbose: print('  add', 'row', l, '+', lam, '* m_%d' % j, 'face max was', round(v, 4))
                break
        if not added or len(rows) > maxrows: return None
    return None

if __name__ == '__main__':
    g6 = sys.argv[1]; m = list(map(int, sys.argv[2].split(','))); a = int(sys.argv[3]); C = list(map(int, sys.argv[4].split(',')))
    rows = trapgen(g6, m, a, C, verbose=True)
    if rows is None: print('no trap found'); sys.exit()
    print('candidate trap with', len(rows), 'rows')
    # exact verification (rows may have fractional lam -> scale to integers)
    from fractions import Fraction
    irows = []
    for r in rows:
        fr = [Fraction(x).limit_denominator(1000) for x in r]
        den = 1
        for f in fr: den = den * f.denominator // np.gcd(den, f.denominator)
        irows.append([int(f * den) for f in fr])
    V.verify(g6, m, [a], irows, [], f'generated trap centre {a}')

def trapgen_start(g6, m, w0, C, maxrows=40, lams=(1, 2, 0.5, 3, 1/3)):
    """Same as trapgen but for an arbitrary start vector w0."""
    G, h, A, M = V.setup(g6, m)
    rows = [[1 if j == k else 0 for j in range(h)] for k in C] + [list(M[k]) for k in C]
    def val(r, w): return sum(r[j] * w[j] for j in range(h))
    if any(val(r, w0) > 1e-12 for r in rows): return None
    for it in range(400):
        viol = None
        for l, r in enumerate(rows):
            for j in range(h):
                if r[j] <= 0: continue
                v = face_max(rows, l, j, M, h)
                if v is not None and v > 1e-9: viol = (l, j, v); break
            if viol: break
        if viol is None: return rows
        l, j, v = viol; added = False
        for lam in lams:
            nr = [rows[l][k] + lam * M[j][k] for k in range(h)]
            if val(nr, w0) <= 1e-12 and nr not in rows: rows.append(nr); added = True; break
        if not added or len(rows) > maxrows: return None
    return None

def trapgen_multi(g6, m, starts, C, maxrows=40, lams=(1, 2, 0.5, 3, 1/3)):
    """Trap containing ALL start vectors in `starts` (hence their convex conic hull)."""
    G, h, A, M = V.setup(g6, m)
    rows = [[1 if j == k else 0 for j in range(h)] for k in C] + [list(M[k]) for k in C]
    def ok(r): return all(sum(r[j] * w[j] for j in range(h)) <= 1e-12 for w in starts)
    if not all(ok(r) for r in rows): return None
    for it in range(400):
        viol = None
        for l, r in enumerate(rows):
            for j in range(h):
                if r[j] <= 0: continue
                v = face_max(rows, l, j, M, h)
                if v is not None and v > 1e-9: viol = (l, j, v); break
            if viol: break
        if viol is None: return rows
        l, j, v = viol; added = False
        for lam in lams:
            nr = [rows[l][k] + lam * M[j][k] for k in range(h)]
            if ok(nr) and nr not in rows: rows.append(nr); added = True; break
        if not added or len(rows) > maxrows: return None
    return None
