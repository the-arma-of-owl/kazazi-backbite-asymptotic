"""CEGAR (J encoded + MJ lazy) for one pattern under hd/star with a large iteration cap; also adds, eagerly, all
2-singleton MJ constraints for every transition block (pairs of distinct edges) to speed up.
Usage: cegar_one.py PATTERN hyp maxiter"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
from mjlib import cross_mj
pat = sys.argv[1]; hyp = sys.argv[2]; maxiter = int(sys.argv[3])
N = len(pat); S = [c != 'T' for c in pat]; h = (N + 2) // 2; tau = N - sum(S)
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
need = tau + 1 if hyp == 'star' else h
for t in range(N):
    if not S[t]: sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], need))
t0 = time.time()
for it in range(1, maxiter + 1):
    r = sol.check()
    if r != z3.sat:
        print(pat, hyp, 'RESULT', r, 'iterations', it, '%.0fs' % (time.time() - t0), flush=True); break
    m = sol.model()
    Aj = [[(i != j and z3.is_true(m.eval(adj(i, j)))) for j in range(N)] for i in range(N)]
    cj = cross_mj(N, lambda p, q: Aj[p % N][q % N], pat, first_only=False)
    if not cj:
        print(pat, hyp, 'RESULT BAD for J+MJ', it, flush=True)
        for t in range(N):
            if not S[t]: print('  T%3d %s %d' % (t, ''.join(pat[j] if Aj[t][j] else ('*' if j == t else '.') for j in range(N)), sum(Aj[t])))
        break
    for (x, y, cert) in cj[:50]:
        sol.add(z3.Not(z3.And([adj(q, u) for (p, q, u) in cert] + [adj(p, u + 1) for (p, q, u) in cert])))
    if it % 500 == 0: print('  iter', it, '%.0fs' % (time.time() - t0), flush=True)
else:
    print(pat, hyp, 'RESULT unknown after', maxiter, flush=True)
