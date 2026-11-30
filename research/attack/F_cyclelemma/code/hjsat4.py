"""Which join families suffice? Hypothesis: T-deg >= h, |S| >= h, no S-S chords (WLOG).
fam:
  all   : all Lemma-J joins
  trans : only joins whose crossing edge (u,u+1) lies in a transition region: u,u+1 in [x0, y0] of a
          T-block whose bounding S-vertices x0,y0 have different classes
  nontr : complement of trans (crossing edge not in a transition region)"""
import sys, z3
N = int(sys.argv[1]); fam = sys.argv[2]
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
    d = [(adj(i, j), 1) for j in range(N) if j != i]
    sol.add(z3.Or(s[i], z3.PbGe(d, h)))
    # pc[i]: class of nearest S-vertex strictly before i ; nc[i]: strictly after i
    sol.add(pc[i] == z3.If(s[(i - 1) % N], A[(i - 1) % N], pc[(i - 1) % N]))
    sol.add(nc[i] == z3.If(s[(i + 1) % N], A[(i + 1) % N], nc[(i + 1) % N]))
sol.add(z3.PbGe([(x, 1) for x in s], h))
for (a, b), v in E.items(): sol.add(z3.Implies(z3.And(s[a], s[b]), z3.Not(v)))
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
def trans_edge(u):
    v = (u + 1) % N
    # edge (u,v) in transition region: not both in S; the S-vertex at or before u (if u in S: u) and at or after v have different classes,
    # and no S-vertex strictly between them (automatic as they are consecutive)
    left = z3.If(s[u], A[u], pc[u]); right = z3.If(s[v], A[v], nc[v])
    return z3.And(z3.Not(z3.And(s[u], s[v])), left != right)
for x in range(N):
    for y in range(N):
        if x == y or y == (x + 1) % N: continue
        diff = z3.And(s[x], s[y], A[x] != A[y]); u = y
        while u != x:
            cond = z3.And(diff, adj(y - 1, u), adj(x + 1, u + 1))
            if fam == 'trans': cond = z3.And(cond, trans_edge(u))
            if fam == 'nontr': cond = z3.And(cond, z3.Not(trans_edge(u)))
            sol.add(z3.Not(cond)); u = (u + 1) % N
sol.add(z3.Or([z3.And(s[i], A[i]) for i in range(N)])); sol.add(z3.Or([z3.And(s[i], z3.Not(A[i])) for i in range(N)]))
sol.add(s[0], A[0])
r = sol.check(); print('N', N, 'fam', fam, r, flush=True)
if r == z3.sat:
    m = sol.model()
    lab = ''.join(('A' if z3.is_true(m.eval(A[i])) else 'B') if z3.is_true(m.eval(s[i])) else 'T' for i in range(N))
    print('pattern', lab)
