"""(STAR) + low T-degrees (2 d(t) <= N for all t in T). Family B or J. Tests whether the low-degree regime is easy."""
import sys, z3
N = int(sys.argv[1]); fam = sys.argv[2]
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
sizeS = z3.Sum([z3.If(x, 1, 0) for x in s])
for i in range(N):
    d = z3.Sum([z3.If(adj(i, j), 1, 0) for j in range(N) if j != i])
    sol.add(z3.Or(s[i], z3.And(d + sizeS >= N + 1, 2 * d <= N)))
for (a, b), v in E.items(): sol.add(z3.Implies(z3.And(s[a], s[b]), z3.Not(v)))
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
for x in range(N):
    for y in range(N):
        if x == y or y == (x + 1) % N: continue
        diff = z3.And(s[x], s[y], A[x] != A[y]); u = y
        while u != x:
            cond = z3.And(diff, adj(y - 1, u), adj(x + 1, u + 1))
            if fam == 'B' and not (u == y or (u + 1) % N == x): cond = None
            if fam == 'Tor': cond = z3.And(cond, z3.Or(z3.Not(s[(x + 1) % N]), z3.Not(s[(y - 1) % N])))
            if fam == 'TT': cond = z3.And(cond, z3.Not(s[(x + 1) % N]), z3.Not(s[(y - 1) % N]))
            if fam == 'Tu': cond = z3.And(cond, z3.Or(z3.Not(s[u]), z3.Not(s[(u + 1) % N])))
            if cond is not None: sol.add(z3.Not(cond))
            u = (u + 1) % N
sol.add(z3.Or([z3.And(s[i], A[i]) for i in range(N)])); sol.add(z3.Or([z3.And(s[i], z3.Not(A[i])) for i in range(N)]))
sol.add(s[0], A[0])
r = sol.check(); print('N', N, 'lowdeg STAR fam', fam, r, flush=True)
if r == z3.sat:
    m = sol.model()
    lab = ''.join(('A' if z3.is_true(m.eval(A[i])) else 'B') if z3.is_true(m.eval(s[i])) else 'T' for i in range(N))
    print('pattern', lab)
