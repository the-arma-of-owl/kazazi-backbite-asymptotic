"""Closure lemma test (CLem): vertex t (position 0) not in S', with d(t) + |S'| >= N+1 (no other degree conditions).
Find: H_J(S' + t) connected, but H_J(S') disconnected (bad bipartition A/B of S').
Connectivity of H_J(S'+t) encoded by reachability from t in <= N rounds."""
import sys, z3
N = int(sys.argv[1]); t = 0
E = {}
def adj(p, q):
    p %= N; q %= N
    if p == q: return z3.BoolVal(False)
    if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
    a, b = min(p, q), max(p, q)
    if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
    return E[(a, b)]
s = [z3.Bool('s_%d' % i) for i in range(N)]; A = [z3.Bool('A_%d' % i) for i in range(N)]
sol = z3.Solver()
for i in range(N):
    for j in range(i + 1, N): adj(i, j)
sol.add(z3.Not(s[t]))
sizeS = z3.Sum([z3.If(x, 1, 0) for x in s])
sol.add(z3.Sum([z3.If(adj(t, j), 1, 0) for j in range(N) if j != t]) + sizeS >= N + 1)
def J(x, y):
    if (y - x) % N == 1 or (x - y) % N == 1: return z3.BoolVal(True)
    terms = []
    for (p, q) in ((x, y), (y, x)):
        u = q
        while u != p:
            terms.append(z3.And(adj(q - 1, u), adj(p + 1, u + 1))); u = (u + 1) % N
    return z3.Or(terms)
Jm = {}
for x in range(N):
    for y in range(x + 1, N):
        Jm[(x, y)] = Jm[(y, x)] = J(x, y)
# membership in S' + t
mem = [z3.Or(s[i], i == t) if False else (z3.BoolVal(True) if i == t else s[i]) for i in range(N)]
# bad partition for S'
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
for x in range(N):
    for y in range(x + 1, N):
        sol.add(z3.Not(z3.And(s[x], s[y], A[x] != A[y], Jm[(x, y)])))
sol.add(z3.Or([z3.And(s[i], A[i]) for i in range(N)])); sol.add(z3.Or([z3.And(s[i], z3.Not(A[i])) for i in range(N)]))
# connectivity of H_J(S'+t): reach[k][v]
R = [[z3.Bool('r_%d_%d' % (k, v)) for v in range(N)] for k in range(N)]
for v in range(N): sol.add(R[0][v] == (v == t))
for k in range(1, N):
    for v in range(N):
        sol.add(R[k][v] == z3.Or(R[k - 1][v], z3.And(mem[v], z3.Or([z3.And(R[k - 1][w], Jm[(w, v)]) for w in range(N) if w != v]))))
for v in range(N): sol.add(z3.Implies(mem[v], R[N - 1][v]))
r = sol.check(); print('N', N, 'CLem counterexample search:', r, flush=True)
if r == z3.sat:
    m = sol.model()
    lab = ''.join(('A' if z3.is_true(m.eval(A[i])) else 'B') if z3.is_true(m.eval(s[i])) else ('t' if i == t else 'T') for i in range(N))
    print('pattern', lab)
    edges = sorted(k for k, v in E.items() if z3.is_true(m.eval(v)))
    print('chords', edges)
