"""Family 'consec': only Lemma-J joins between x,y lying in two runs that are consecutive on C
(the forward arc x->y, or y->x, has the form S* T+ S*). Full hypothesis otherwise."""
import sys, z3
N = int(sys.argv[1]); n = N + 1; h = (n + 1) // 2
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
for i in range(N):
    sol.add(z3.Or(s[i], z3.PbGe([(adj(i, j), 1) for j in range(N) if j != i], h)))
sol.add(z3.PbGe([(x, 1) for x in s], h))
for (a, b), v in E.items(): sol.add(z3.Implies(z3.And(s[a], s[b]), z3.Not(v)))
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
def arc(p, q):
    L = []; k = p
    while True:
        L.append(k)
        if k == q: break
        k = (k + 1) % N
    return L
def pattern(p, q):
    L = arc(p, q); opts = []
    # choose i<j: L[0..i] in S, L[i+1..j-1] in T (nonempty), L[j..] in S
    for i in range(len(L)):
        for j in range(i + 2, len(L)):
            opts.append(z3.And([s[L[k]] for k in range(0, i + 1)] + [z3.Not(s[L[k]]) for k in range(i + 1, j)] + [s[L[k]] for k in range(j, len(L))]))
    return z3.Or(opts) if opts else z3.BoolVal(False)
for x in range(N):
    for y in range(N):
        if x == y or y == (x + 1) % N: continue
        diff = z3.And(s[x], s[y], A[x] != A[y], z3.Or(pattern(x, y), pattern(y, x))); u = y
        while u != x:
            sol.add(z3.Not(z3.And(diff, adj(y - 1, u), adj(x + 1, u + 1)))); u = (u + 1) % N
sol.add(z3.Or([z3.And(s[i], A[i]) for i in range(N)])); sol.add(z3.Or([z3.And(s[i], z3.Not(A[i])) for i in range(N)]))
sol.add(s[0], A[0])
r = sol.check(); print('N', N, 'fam consec', r, flush=True)
if r == z3.sat:
    m = sol.model()
    print('pattern', ''.join(('A' if z3.is_true(m.eval(A[i])) else 'B') if z3.is_true(m.eval(s[i])) else 'T' for i in range(N)))
