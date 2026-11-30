#!/usr/bin/env python3
"""Minimal invariant convex cone K* containing a start state (exact rational arithmetic).

Dynamics: part j may be fed while m_j(w) = (Mw)_j > 0, M = 2A - J.  From w, feeding j by s <= m_j(w) is allowed.
K invariant iff for all w in K: w + s e_j in K for 0 <= s <= m_j(w) whenever m_j(w) >= 0.
Iteration: K_{i+1} = cone(G_i u L_j(gens(K_i cap {m_j >= 0}))), L_j(w) = w + m_j(w) e_j  (linear).
If K_i stabilises and contains no typical point (m > 0 everywhere) -> certified convex trap (reachable set inside).
If some K_i contains a typical point -> no convex trap (inconclusive)."""
import sys
from fractions import Fraction as Fr
import numpy as np
import networkx as nx
from scipy.optimize import linprog

def setup(g6):
    G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes()
    A = [[1 if G.has_edge(i, j) else 0 for j in range(h)] for i in range(h)]
    M = [[2 * A[i][j] - 1 for j in range(h)] for i in range(h)]
    return G, h, A, M

def marg(M, w, j): return sum(M[j][k] * w[k] for k in range(len(w)))

def normalize(w):
    s = sum(w)
    return tuple(x / s for x in w)

def in_cone(G, x):
    """LP: is x in cone(G)? (float LP)"""
    if not G: return False
    Am = np.array(G, float).T; b = np.array(x, float)
    res = linprog(np.zeros(len(G)), A_eq=Am, b_eq=b, bounds=[(0, None)] * len(G), method='highs')
    return res.status == 0 and np.allclose(Am @ res.x, b, atol=1e-9)

def prune(G):
    G = list(dict.fromkeys(G)); out = list(G); i = 0
    while i < len(out):
        rest = out[:i] + out[i + 1:]
        if in_cone(rest, out[i]): out = rest
        else: i += 1
    return out

def typical_in_cone(G, M, h):
    # max t s.t. w = sum lam g, sum w = 1, (Mw)_k >= t
    n = len(G); Gm = np.array(G, float)  # n x h
    c = np.zeros(n + 1); c[-1] = -1
    Aub = []; bub = []
    Mm = np.array(M, float)
    MG = Gm @ Mm.T  # n x h : (M g)_k
    for k in range(h):
        row = np.zeros(n + 1); row[:n] = -MG[:, k]; row[-1] = 1; Aub.append(row); bub.append(0)
    Aeq = [np.r_[Gm.sum(axis=1), 0]]
    res = linprog(c, A_ub=np.array(Aub), b_ub=bub, A_eq=np.array(Aeq), b_eq=[1], bounds=[(0, None)] * n + [(None, None)], method='highs')
    return -res.fun if res.status == 0 else None

def iterate(g6, start, maxit=40, verbose=False):
    Gr, h, A, M = setup(g6)
    gens = [normalize([Fr(x) for x in start])]
    for it in range(maxit):
        new = []
        for j in range(h):
            pos = [g for g in gens if marg(M, g, j) >= 0]
            negs = [g for g in gens if marg(M, g, j) < 0]
            cut = []
            for g in pos:
                mg = marg(M, g, j)
                if mg == 0: continue
                for q in negs:
                    mq = marg(M, q, j)
                    cut.append(normalize([mg * q[k] - mq * g[k] for k in range(h)]))
            for g in pos + cut:
                mg = marg(M, g, j)
                img = list(g); img[j] += mg
                new.append(normalize(img))
                if mg == 0: new.append(g)
            new.extend(cut)
        cand = prune(gens + new)
        t = typical_in_cone(cand, M, h)
        if verbose: print(f'  it {it}: gens {len(cand)}, max min-margin in hull {t:.6f}')
        if t is not None and t > 1e-12: return 'NO_CONVEX_TRAP', it, cand
        if set(cand) == set(gens): return 'CONVEX_TRAP', it, cand
        gens = cand
    return 'UNDECIDED', maxit, gens

def star(A, m, a):
    h = len(m); w = [0] * h
    for b in range(h):
        if A[a][b]: w[b] = m[b]; w[a] += m[b]
    return w

if __name__ == '__main__':
    g6 = sys.argv[1]; m = list(map(int, sys.argv[2].split(',')))
    Gr, h, A, M = setup(g6)
    centres = range(h) if len(sys.argv) < 4 else map(int, sys.argv[3].split(','))
    for a in centres:
        res, it, gens = iterate(g6, star(A, m, a), verbose=False)
        print('centre', a, res, 'after', it, 'iterations,', len(gens), 'generators', flush=True)
