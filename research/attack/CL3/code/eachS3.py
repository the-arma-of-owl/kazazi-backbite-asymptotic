"""(HD) on T (d >= h), S-S chords allowed; for D in a range, which interior S-vertices are killed by d(s) >= D.
Usage: eachS3.py PATTERN Dlist"""
import sys, z3
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
pat = sys.argv[1]; Ds = [int(v) for v in sys.argv[2].split(',')]
N = len(pat); S = [c != 'T' for c in pat]; h = (N + 2) // 2; tau = N - sum(S)
E = {}
def adj(p, q):
    p %= N; q %= N
    if p == q: return z3.BoolVal(False)
    if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
    a, b = min(p, q), max(p, q)
    if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
    return E[(a, b)]
sol = z3.Solver()
add_bad_constraints(sol, pat, adj, 'J')
for t in range(N):
    if not S[t]: sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], h))
ints = [v for v in range(N) if S[v] and S[(v-1)%N] and S[(v+1)%N]]
for D in Ds:
    killed = []
    for v in ints:
        sol.push(); sol.add(z3.PbGe([(adj(v, j), 1) for j in range(N) if j != v], D))
        if sol.check() == z3.unsat: killed.append(v)
        sol.pop()
    print(pat, 'tau', tau, 'h', h, 'D', D, 'killed', len(killed), 'of', len(ints), 'interior S')
