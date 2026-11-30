"""CEGAR: fixed pattern, (HD) (T >= h; optional S-degree bound with S-S chords), Lemma J encoded, MJ added lazily.
Usage: cegar_mj.py PATTERN [mode: hd|full|star] [kmax] [maxiter]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
from mjlib import cross_mj
pat = sys.argv[1]; mode = sys.argv[2] if len(sys.argv) > 2 else 'hd'
kmax = int(sys.argv[3]) if len(sys.argv) > 3 else 99; maxiter = int(sys.argv[4]) if len(sys.argv) > 4 else 2000
N = len(pat); S = [c != 'T' for c in pat]; h = (N + 2) // 2; tau = N - sum(S)
E = {}
def adj(p, q):
    p %= N; q %= N
    if p == q: return z3.BoolVal(False)
    if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
    a, b = min(p, q), max(p, q)
    if mode != 'full' and S[a] and S[b]: return z3.BoolVal(False)
    if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
    return E[(a, b)]
sol = z3.Solver()
add_bad_constraints(sol, pat, adj, 'J')
need = tau + 1 if mode == 'star' else h
for t in range(N):
    if not S[t]: sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], need))
    elif mode == 'full': sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], h - 1))
t0 = time.time(); it = 0
while True:
    r = sol.check(); it += 1
    if r != z3.sat:
        print(pat, mode, 'kmax', kmax, 'RESULT', r, 'after', it, 'iterations', '%.1fs' % (time.time() - t0), flush=True); break
    m = sol.model()
    A = [[False] * N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            if i != j: A[i][j] = z3.is_true(m.eval(adj(i, j)))
    adjf = lambda p, q: A[p % N][q % N]
    cj = cross_mj(N, adjf, pat, kmax)
    if not cj:
        print(pat, mode, 'kmax', kmax, 'RESULT bad-for-J+MJ found after', it, 'iterations', '%.1fs' % (time.time() - t0), flush=True)
        nb = {i: [j for j in range(N) if A[i][j]] for i in range(N)}
        for t in range(N):
            if not S[t]: print('  T%3d %s d=%d' % (t, ''.join(pat[j] if j in nb[t] else ('*' if j == t else '.') for j in range(N)), len(nb[t])))
        break
    x, y, cert = cj[0]
    lits = []
    for (p, q, u) in cert:
        lits.append(adj(q, u)); lits.append(adj(p, u + 1))
    sol.add(z3.Not(z3.And(lits)))
    if it >= maxiter:
        print(pat, mode, 'kmax', kmax, 'RESULT unknown (maxiter)', '%.1fs' % (time.time() - t0), flush=True); break
