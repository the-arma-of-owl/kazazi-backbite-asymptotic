"""LP relaxation of a fixed labelled pattern (Lemma J family, no S-S chords), with Farkas certificate.
Degree bound 'need' for T-vertices in the set given by mode: 'all' T, 'ends' (transition ends).
Usage: lpdual.py PATTERN need [mode]"""
import sys, numpy as np
from scipy.optimize import linprog
pat = sys.argv[1]; need = int(sys.argv[2]); mode = sys.argv[3] if len(sys.argv) > 3 else 'all'
N = len(pat); S = [c != 'T' for c in pat]
def cls_left(i):
    j = (i - 1) % N
    while not S[j]: j = (j - 1) % N
    return pat[j]
def cls_right(i):
    j = (i + 1) % N
    while not S[j]: j = (j + 1) % N
    return pat[j]
def is_end(t):
    return (not S[t]) and cls_left(t) != cls_right(t) and (S[(t - 1) % N] or S[(t + 1) % N])
var = {}; vname = []
def key(p, q):
    p %= N; q %= N
    if p == q: return None
    if (p - q) % N in (1, N - 1): return 'cyc'
    a, b = min(p, q), max(p, q)
    if S[a] and S[b]: return 'zero'
    if (a, b) not in var: var[(a, b)] = len(var); vname.append((a, b))
    return var[(a, b)]
for i in range(N):
    for j in range(i + 1, N): key(i, j)
nv = len(var)
rows = []; rhs = []; names = []; fixed0 = {}
for t in range(N):
    if S[t]: continue
    if mode == 'ends' and not is_end(t): continue
    r = np.zeros(nv)
    for q in range(N):
        k = key(t, q)
        if isinstance(k, int): r[k] -= 1
    rows.append(r); rhs.append(-(need - 2)); names.append(('deg', t))
for x in range(N):
    for y in range(N):
        if x == y or not S[x] or not S[y] or pat[x] == pat[y] or y == (x + 1) % N: continue
        u = y
        while u != x:
            up = (u + 1) % N
            k1 = key(y - 1, u); k2 = key(x + 1, up)
            if k1 == 'zero' or k2 == 'zero': u = up; continue
            if k1 == 'cyc' and k2 == 'cyc': print('trivial'); sys.exit()
            if k1 == 'cyc': fixed0.setdefault(k2, (x, y, u))
            elif k2 == 'cyc': fixed0.setdefault(k1, (x, y, u))
            else:
                r = np.zeros(nv); r[k1] += 1; r[k2] += 1
                rows.append(r); rhs.append(1); names.append(('J', x, y, u, vname[k1], vname[k2]))
            u = up
A = np.array(rows); b = np.array(rhs)
bounds = [(0, 0) if k in fixed0 else (0, 1) for k in range(nv)]
res = linprog(np.zeros(nv), A_ub=A, b_ub=b, bounds=bounds, method='highs')
print('pattern', pat, 'N', N, 'need', need, 'mode', mode, 'feasible' if res.status == 0 else 'INFEASIBLE')
if res.status == 2:
    # Farkas: y >= 0 (rows), w >= 0 (upper bounds 1 on free vars), z free-sign for fixed vars:
    # find y,w: A^T y + w - g = 0 with g >= 0 on free vars (x>=0), g free on fixed0 vars;  b^T y + sum w <= -1
    m = len(rows); free = [k for k in range(nv) if k not in fixed0]
    # variables: y (m), w (len free), g (nv) with g>=0 for free, g unbounded for fixed
    nvar = m + len(free) + nv
    Aeq = np.zeros((nv, nvar)); beq = np.zeros(nv)
    Aeq[:, :m] = A.T
    for idx, k in enumerate(free): Aeq[k, m + idx] = 1
    for k in range(nv): Aeq[k, m + len(free) + k] = -1
    c = np.concatenate([b, np.ones(len(free)), np.zeros(nv)])
    bnds = [(0, None)] * (m + len(free)) + [((0, None) if k not in fixed0 else (None, None)) for k in range(nv)]
    Aub = np.zeros((1, nvar)); Aub[0, :] = c
    r2 = linprog(np.concatenate([np.zeros(m), np.ones(len(free)) * 0, np.zeros(nv)]) + 0, A_ub=Aub, b_ub=[-1], A_eq=Aeq, b_eq=beq, bounds=bnds, method='highs')
    if r2.status == 0:
        yv = r2.x[:m]
        print('certificate rows with weight:')
        for i in range(m):
            if yv[i] > 1e-7: print('  %.3f' % yv[i], names[i])
