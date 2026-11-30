"""Variants of the T-degree hypothesis for H_J connectivity (no S-S chords WLOG, |S|>=h).
mode ee: only T-entries/exits need degree >= h (other T-vertices: >= kint)
mode cnt: at most K T-vertices of degree h-1 (others >= h)   [as hjsat2]
mode sum: all T-degrees >= h-1 and sum over T of (deg - (h-1)) >= |T| - K"""
import sys, z3
N = int(sys.argv[1]); mode = sys.argv[2]; K = int(sys.argv[3]) if len(sys.argv) > 3 else 0
n = N + 1; h = (n + 1) // 2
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
degs = []
for i in range(N):
    d = z3.Sum([z3.If(adj(i, j), 1, 0) for j in range(N) if j != i]); degs.append(d)
    if mode == 'ee':
        edge_t = z3.Or(s[(i - 1) % N], s[(i + 1) % N])
        sol.add(z3.Or(s[i], z3.Implies(edge_t, d >= h), d >= K))
    elif mode == 'sum':
        sol.add(z3.Or(s[i], d >= h - 1))
if mode == 'sum':
    sol.add(z3.Sum([z3.If(s[i], 0, degs[i] - (h - 1)) for i in range(N)]) >= z3.Sum([z3.If(s[i], 0, 1) for i in range(N)]) - K)
sol.add(z3.PbGe([(x, 1) for x in s], h))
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
r = sol.check(); print('N', N, 'mode', mode, 'K', K, r, flush=True)
if r == z3.sat:
    m = sol.model()
    lab = ''.join(('A' if z3.is_true(m.eval(A[i])) else 'B') if z3.is_true(m.eval(s[i])) else 'T' for i in range(N))
    print('pattern', lab)
    for i in range(N):
        if lab[i] == 'T':
            nb = [j for j in range(N) if j != i and z3.is_true(m.eval(adj(i, j)))]
            print('  T', i, 'deg', len(nb), 'N', ''.join(lab[j] if j in nb else '.' for j in range(N)))
