"""Check a list of open-case patterns under (HD) (T-degrees >= (N+1)/2, no S-S chords) with Lemma J encoded and
MJ added lazily (CEGAR).  Usage: check_open.py patternfile [start] [step] [maxiter]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
from mjlib import cross_mj
pats = [l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
start = int(sys.argv[2]) if len(sys.argv) > 2 else 0; step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
maxiter = int(sys.argv[4]) if len(sys.argv) > 4 else 50000
def run(pat):
    N = len(pat); S = [c != 'T' for c in pat]; h = (N + 2) // 2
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
        if not S[t]: sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], h))
    for it in range(1, maxiter + 1):
        r = sol.check()
        if r == z3.unsat: return 'unsat', it
        if r != z3.sat: return 'unknown', it
        m = sol.model()
        Aj = [[(i != j and z3.is_true(m.eval(adj(i, j)))) for j in range(N)] for i in range(N)]
        cj = cross_mj(N, lambda p, q: Aj[p % N][q % N], pat, first_only=False)
        if not cj: return 'BAD', it
        for (x, y, cert) in cj[:40]:
            sol.add(z3.Not(z3.And([adj(q, u) for (p, q, u) in cert] + [adj(p, u + 1) for (p, q, u) in cert])))
    return 'maxiter', maxiter
t0 = time.time(); stats = {}; worst = 0
for i in range(start, len(pats), step):
    res, it = run(pats[i]); stats[res] = stats.get(res, 0) + 1; worst = max(worst, it)
    if res != 'unsat': print(res, it, pats[i], flush=True)
print('done', sys.argv[1], 'slice', start, step, stats, 'max iterations', worst, '%.0fs' % (time.time() - t0), flush=True)
