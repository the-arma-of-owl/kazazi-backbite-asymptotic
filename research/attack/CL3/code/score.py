"""Fixed pattern; T-degrees >= h for all T (or ends); S-S chords allowed; find a minimal set of S-vertices whose
degree bound (>= h-1) makes the bad-configuration model UNSAT.  Usage: score.py PATTERN [Twho]"""
import sys, z3
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
pat = sys.argv[1]; Twho = sys.argv[2] if len(sys.argv) > 2 else 'all'
N = len(pat); S = [c != 'T' for c in pat]; h = (N + 2) // 2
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
    if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
    return E[(a, b)]
sol = z3.Solver()
add_bad_constraints(sol, pat, adj, 'J')
for t in range(N):
    if not S[t] and (Twho == 'all' or is_end(t)):
        sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], h))
G = {}
for v in range(N):
    if S[v]:
        g = z3.Bool('g_%d' % v); G[g] = v
        sol.add(z3.Implies(g, z3.PbGe([(adj(v, j), 1) for j in range(N) if j != v], h - 1)))
r = sol.check(list(G)); print(pat, 'with all S bounds:', r)
if r == z3.unsat:
    core = [G[g] for g in sol.unsat_core()]
    cur = list(core)
    for v in list(cur):
        trial = [g for g in G if G[g] in cur and G[g] != v]
        if sol.check(trial) == z3.unsat: cur.remove(v)
    print('minimal S-vertex set:', sorted(cur), ' labels:', ''.join(pat[v] for v in sorted(cur)))
