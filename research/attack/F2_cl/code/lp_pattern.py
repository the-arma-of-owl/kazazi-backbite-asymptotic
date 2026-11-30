"""LP relaxation of the fixed-pattern bad-configuration problem.
Variables x_{pq} in [0,1] for chords (no S-S chords).  Constraints:
  degree:  sum_q x_{tq} + 2 >= need   for t in T
  joins :  x_{c,u} + x_{a,u+1} <= 1 for each Lemma-J instance (cycle edges are constant 1).
Reports feasibility; if infeasible, prints the Farkas dual (which constraints carry weight).
Usage: lp_pattern.py PATTERN hyp(star|dirac|half|kK) [fam]"""
import sys, numpy as np
from scipy.optimize import linprog
pat = sys.argv[1]; hyp = sys.argv[2]; fam = sys.argv[3] if len(sys.argv) > 3 else 'J'
N = len(pat); S = [c != 'T' for c in pat]; tau = N - sum(S)
need = {'star': tau + 1, 'dirac': (N + 2) // 2, 'half': (N + 1) // 2}.get(hyp) if not hyp.startswith('k') else tau + 1 + int(hyp[1:])
var = {}
def key(p, q):
    p %= N; q %= N
    if p == q: return None
    if (p - q) % N in (1, N - 1): return 'cyc'
    a, b = min(p, q), max(p, q)
    if S[a] and S[b]: return 'zero'
    if (a, b) not in var: var[(a, b)] = len(var)
    return var[(a, b)]
for i in range(N):
    for j in range(i + 1, N): key(i, j)
nv = len(var)
A_ub = []; b_ub = []; names = []; fixed0 = set()
def row(): return np.zeros(nv)
for t in range(N):
    if S[t]: continue
    r = row()
    for q in range(N):
        k = key(t, q)
        if isinstance(k, int): r[k] -= 1
    A_ub.append(r); b_ub.append(-(need - 2)); names.append(('deg', t))
infeasible_trivial = False
for x in range(N):
    for y in range(N):
        if x == y or not S[x] or not S[y] or pat[x] == pat[y] or y == (x + 1) % N: continue
        u = y
        while u != x:
            up = (u + 1) % N
            k1 = key(y - 1, u); k2 = key(x + 1, up)
            if k1 == 'zero' or k2 == 'zero':
                u = up; continue
            if k1 == 'cyc' and k2 == 'cyc':
                infeasible_trivial = True
            elif k1 == 'cyc':
                fixed0.add(k2)
            elif k2 == 'cyc':
                fixed0.add(k1)
            else:
                r = row(); r[k1] += 1; r[k2] += 1
                A_ub.append(r); b_ub.append(1); names.append(('J', x, y, u))
            u = up
for i in range(N):
    if S[i] and S[(i + 1) % N] and pat[i] != pat[(i + 1) % N]: infeasible_trivial = True
if infeasible_trivial:
    print('trivially infeasible'); sys.exit()
bounds = [(0, 0) if k in fixed0 else (0, 1) for k in range(nv)]
res = linprog(np.zeros(nv), A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=bounds, method='highs')
print('pattern', pat, 'N', N, 'tau', tau, 'need', need, 'vars', nv, 'fixed0', len(fixed0), 'rows', len(A_ub), 'LP status', res.status, res.message)
