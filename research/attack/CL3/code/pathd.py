"""Fixed pattern under (HD) (T >= h, no S-degree bound, no S-S chords) with a join family.  Usage: pathd.py PATTERN fam"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
pat = sys.argv[1]; fam = sys.argv[2]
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
sol = z3.Solver(); sol.set('timeout', 600000)
add_bad_constraints(sol, pat, adj, fam)
for t in range(N):
    if not S[t]: sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], h))
t0 = time.time(); r = sol.check()
print(pat, 'HD fam', fam, r, '%.1fs' % (time.time() - t0), flush=True)
