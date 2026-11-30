"""z3 check of a fixed pattern: degree bounds for T vertices in set 'who' (all|ends), Lemma-J family.
Usage: patcheck.py PATTERN dmin who"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
pat = sys.argv[1]; dmin = int(sys.argv[2]); who = sys.argv[3]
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
t0 = time.time(); r = sol.check()
print(pat, 'N', N, 'dmin', dmin, who, r, '%.1fs' % (time.time() - t0))
