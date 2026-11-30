"""Replace degree conditions by the SAME-RUN property: every T-vertex t has a run containing x,y with x+1~t, y-1~t.
Optionally only for T-vertices in transition blocks.  Optionally |S|>=h.  No S-S chords (WLOG)."""
import sys, z3
N = int(sys.argv[1]); opt = sys.argv[2] if len(sys.argv) > 2 else ''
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
pc = [z3.Bool('pc_%d' % i) for i in range(N)]; nc = [z3.Bool('nc_%d' % i) for i in range(N)]
sol = z3.Solver()
for i in range(N):
    for j in range(i + 1, N): adj(i, j)
for i in range(N):
    sol.add(pc[i] == z3.If(s[(i - 1) % N], A[(i - 1) % N], pc[(i - 1) % N]))
    sol.add(nc[i] == z3.If(s[(i + 1) % N], A[(i + 1) % N], nc[(i + 1) % N]))
def inrun(x, y):
    # x,y in S and in the same run: all vertices on the forward arc from x to y are in S, or from y to x
    def arcS(p, q):
        lst = []; k = p
        while True:
            lst.append(s[k])
            if k == q: break
            k = (k + 1) % N
        return z3.And(lst)
    return z3.Or(arcS(x, y), arcS(y, x))
for t in range(N):
    sr = z3.Or([z3.And(adj(x + 1, t), adj(y - 1, t), inrun(x, y)) for x in range(N) for y in range(N)])
    cond = sr
    if 'trans' in opt:
        # only required if t lies in a transition block: t in T and pc[t] != nc[t]
        sol.add(z3.Implies(z3.And(z3.Not(s[t]), pc[t] != nc[t]), sr))
    else:
        sol.add(z3.Or(s[t], sr))
import os
kb = int(os.environ.get('KB', '0'))
if 'S' in opt: sol.add(z3.PbGe([(x, 1) for x in s], h - kb))
if 'deg3' in opt:
    for i in range(N): sol.add(z3.Or(s[i], z3.PbGe([(adj(i, j), 1) for j in range(N) if j != i], 3)))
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
r = sol.check(); print('N', N, 'opt', opt, r, flush=True)
if r == z3.sat:
    m = sol.model()
    lab = ''.join(('A' if z3.is_true(m.eval(A[i])) else 'B') if z3.is_true(m.eval(s[i])) else 'T' for i in range(N))
    print('pattern', lab)
    for i in range(N):
        if lab[i] == 'T':
            nb = [j for j in range(N) if j != i and z3.is_true(m.eval(adj(i, j)))]
            print('  T', i, 'deg', len(nb), 'N', ''.join(lab[j] if j in nb else '.' for j in range(N)))
