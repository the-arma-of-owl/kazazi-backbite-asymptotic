"""For a fixed pattern under (HD) + S-S chords allowed: which single S-vertex degree bounds (>= h-1) kill it?
Usage: eachS.py PATTERN"""
import sys, z3
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
pat = sys.argv[1]
N = len(pat); S = [c != 'T' for c in pat]; h = (N + 2) // 2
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
G = {}
for v in range(N):
    if S[v]:
        g = z3.Bool('g_%d' % v); G[v] = g
        sol.add(z3.Implies(g, z3.PbGe([(adj(v, j), 1) for j in range(N) if j != v], h - 1)))
res = {}
for v in G:
    res[v] = sol.check([G[v]])
kind = lambda v: ('int' if S[(v-1)%N] and S[(v+1)%N] else ('first' if not S[(v-1)%N] and S[(v+1)%N] else ('last' if S[(v-1)%N] and not S[(v+1)%N] else 'single')))
print(pat)
print('killing single S-vertices:', [(v, pat[v], kind(v)) for v in G if res[v] == z3.unsat])
print('non-killing:', [(v, pat[v], kind(v)) for v in G if res[v] != z3.unsat])
