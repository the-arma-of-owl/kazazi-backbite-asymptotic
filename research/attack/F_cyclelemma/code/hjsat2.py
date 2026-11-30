"""Near-miss search: Dirac-type hypothesis (T-deg >= h, |S| >= h, no S-degree cond) but allow exactly K T-vertices
with degree h-1.  Prints structure."""
import sys, z3
N = int(sys.argv[1]); K = int(sys.argv[2]); n = N + 1; half = (n + 1) // 2
E = {}
def adj(p, q):
    p %= N; q %= N
    if p == q: return z3.BoolVal(False)
    if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
    a, b = min(p, q), max(p, q)
    if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
    return E[(a, b)]
s = [z3.Bool('s_%d' % i) for i in range(N)]; A = [z3.Bool('A_%d' % i) for i in range(N)]
low = [z3.Bool('low_%d' % i) for i in range(N)]
sol = z3.Solver()
for i in range(N):
    for j in range(i + 1, N): adj(i, j)
for i in range(N):
    d = [(adj(i, j), 1) for j in range(N) if j != i]
    sol.add(z3.Or(s[i], z3.PbGe(d, half), z3.And(low[i], z3.PbGe(d, half - 1))))
sol.add(z3.PbLe([(x, 1) for x in low], K))
sol.add(z3.PbGe([(x, 1) for x in s], half))
# no S-S chords (WLOG worst case)
for (a, b), v in E.items(): sol.add(z3.Implies(z3.And(s[a], s[b]), z3.Not(v)))
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
for x in range(N):
    for y in range(N):
        if x == y or y == (x + 1) % N: continue
        diff = z3.And(s[x], s[y], A[x] != A[y]); u = y
        while u != x:
            sol.add(z3.Not(z3.And(diff, adj(y - 1, u), adj(x + 1, u + 1)))); u = (u + 1) % N
sol.add(z3.Or([z3.And(s[i], A[i]) for i in range(N)])); sol.add(z3.Or([z3.And(s[i], z3.Not(A[i])) for i in range(N)]))
sol.add(s[0], A[0])
r = sol.check(); print('N', N, 'K', K, r)
if r == z3.sat:
    m = sol.model()
    lab = ''.join(('A' if z3.is_true(m.eval(A[i])) else 'B') if z3.is_true(m.eval(s[i])) else ('t' if z3.is_true(m.eval(low[i])) else 'T') for i in range(N))
    print('pattern', lab)
    for i in range(N):
        if not z3.is_true(m.eval(s[i])):
            nb = [j for j in range(N) if j != i and z3.is_true(m.eval(adj(i, j)))]
            print('  T', i, 'deg', len(nb), 'N', ''.join(lab[j] if j in nb else '.' for j in range(N)))
