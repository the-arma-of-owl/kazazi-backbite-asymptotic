"""Local question: under Dirac-type bounds, are two consecutive runs R (before T-block W) and R' (after W) always
joined directly (some Lemma J join between x in R and y in R', either orientation)?
Model: fix W = positions 1..m (T), R = run ending at 0, R' = run starting at m+1. Search for a configuration where no
direct join exists.  Usage: local.py N m dmin smin [allT|Wonly]"""
import sys, z3, time
N = int(sys.argv[1]); m = int(sys.argv[2]); dmin = int(sys.argv[3]); smin = int(sys.argv[4]); mode = sys.argv[5] if len(sys.argv) > 5 else 'allT'
E = {}
def adj(p, q):
    p %= N; q %= N
    if p == q: return z3.BoolVal(False)
    if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
    a, b = min(p, q), max(p, q)
    if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
    return E[(a, b)]
s = [z3.Bool('s_%d' % i) for i in range(N)]
R = [z3.Bool('R_%d' % i) for i in range(N)]   # membership in run R (ending at 0)
Rp = [z3.Bool('Rp_%d' % i) for i in range(N)] # membership in run R' (starting at m+1)
sol = z3.Solver()
for i in range(N):
    for j in range(i + 1, N): adj(i, j)
for (a, b), v in E.items(): sol.add(z3.Implies(z3.And(s[a], s[b]), z3.Not(v)))
sol.add(s[0], s[(m + 1) % N])
for i in range(1, m + 1): sol.add(z3.Not(s[i]))
# R = maximal run containing 0 going backwards; R' = maximal run containing m+1 going forward
sol.add(R[0]); sol.add(Rp[(m + 1) % N])
for i in range(N):
    if i != 0: sol.add(R[i] == z3.And(s[i], R[(i + 1) % N]) if i not in range(1, m + 1) else z3.Not(R[i]))
for i in range(N):
    if i != (m + 1) % N: sol.add(Rp[i] == z3.And(s[i], Rp[(i - 1) % N]) if i not in range(1, m + 1) else z3.Not(Rp[i]))
# R and R' must be different runs (some T between them on the other side)
sol.add(z3.Or([z3.Not(s[i]) for i in range(m + 1, N)]))
sol.add(z3.PbGe([(x, 1) for x in s], smin))
for i in range(N):
    d = [(adj(i, j), 1) for j in range(N) if j != i]
    if mode == 'allT': sol.add(z3.Or(s[i], z3.PbGe(d, dmin)))
    else:
        if 1 <= i <= m: sol.add(z3.PbGe(d, dmin))
for x in range(N):
    for y in range(N):
        if x == y or y == (x + 1) % N: continue
        for (X, Y) in ((R, Rp), (Rp, R)):
            pair = z3.And(X[x], Y[y])
            u = y
            while u != x:
                sol.add(z3.Not(z3.And(pair, adj(y - 1, u), adj(x + 1, u + 1))))
                u = (u + 1) % N
t0 = time.time(); r = sol.check()
print('N', N, 'm', m, 'dmin', dmin, 'smin', smin, mode, r, '%.1fs' % (time.time() - t0))
if r == z3.sat:
    mm = sol.model()
    lab = ''.join(('R' if z3.is_true(mm.eval(R[i])) else ('Q' if z3.is_true(mm.eval(Rp[i])) else 'S')) if z3.is_true(mm.eval(s[i])) else 'T' for i in range(N))
    print(lab)
