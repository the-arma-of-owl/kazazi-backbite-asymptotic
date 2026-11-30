"""Solve a fixed pattern (Lemma-J bad, degree bounds on T in 'who'), print the configuration and verify it
independently (check.py is_bad / components, and hj_port exact port of hjtest.c). Save adjacency to data/.
Usage: patsolve.py PATTERN dmin who [outname]"""
import sys, z3, time, os
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
import check
pat = sys.argv[1]; dmin = int(sys.argv[2]); who = sys.argv[3]; out = sys.argv[4] if len(sys.argv) > 4 else None
N = len(pat); S = [c != 'T' for c in pat]
def cls_left(i):
    j = (i - 1) % N
    while not S[j]: j = (j - 1) % N
    return pat[j]
def cls_right(i):
    j = (i + 1) % N
    while not S[j]: j = (j + 1) % N
    return pat[j]
def is_end(t): return (not S[t]) and cls_left(t) != cls_right(t) and (S[(t - 1) % N] or S[(t + 1) % N])
E = {}
def adj(p, q):
    p %= N; q %= N
    if p == q: return z3.BoolVal(False)
    if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
    a, b = min(p, q), max(p, q)
    if S[a] and S[b]: return z3.BoolVal(False)
    if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
    return E[(a, b)]
sol = z3.Solver()
add_bad_constraints(sol, pat, adj, 'J')
for t in range(N):
    if S[t]: continue
    if who == 'ends' and not is_end(t): continue
    sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], dmin))
r = sol.check(); print(pat, r)
if r != z3.sat: sys.exit()
m = sol.model()
nb = {i: [j for j in range(N) if j != i and z3.is_true(m.eval(adj(i, j)))] for i in range(N)}
for t in range(N):
    if not S[t]:
        print('  T%3d %s d=%d' % (t, ''.join(pat[j] if j in nb[t] else ('*' if j == t else '.') for j in range(N)), len(nb[t])))
print('is_bad (check.py):', check.is_bad(pat, nb))
comps = check.components(pat, nb); print('H_J components:', len(comps), [sorted(c) for c in comps])
sys.path.insert(0, os.path.expanduser('~/matematik/kazazi/attack/F2_cl/code'))
from hj_port import hj_connected
Aset = {i: set(nb[i]) for i in range(N)}
print('hj_port connected:', hj_connected(N, S, Aset)[0])
mindeg_T = min(len(nb[t]) for t in range(N) if not S[t]); print('min T-degree', mindeg_T, ' |S|', sum(S), ' N', N, '(N+1)/2 =', (N + 1) / 2)
if out:
    n = N + 1
    rows = []
    for i in range(n):
        row = ''
        for j in range(n):
            if i == N and j < N: row += '1' if S[j] else '0'
            elif j == N and i < N: row += '1' if S[i] else '0'
            elif i < N and j < N: row += '1' if j in nb[i] else '0'
            else: row += '0'
        rows.append(row)
    open(out, 'w').write('%d\n' % n + '\n'.join(rows) + '\n')
    print('saved', out)
