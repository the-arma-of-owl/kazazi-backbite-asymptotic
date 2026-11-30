"""Test lemma (TL'): t in T with d(t) >= |T|+1 (only this degree condition, plus optional (STAR) for all T),
(A,B) bad for S (no cross H_J edge), and t is H_J(S+{t})-adjacent to both an A-vertex and a B-vertex.
Expect UNSAT if (TL') holds. mode: 'tonly' = degree condition only at t; 'star' = (STAR) at all T-vertices."""
import sys, z3
N = int(sys.argv[1]); mode = sys.argv[2]; tpos = 0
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
sizeT = z3.Sum([z3.If(x, 0, 1) for x in s])
def deg(i): return z3.Sum([z3.If(adj(i, j), 1, 0) for j in range(N) if j != i])
sol.add(z3.Not(s[tpos]))
if mode == 'tonly': sol.add(deg(tpos) >= sizeT + 1)
else:
    for i in range(N): sol.add(z3.Or(s[i], deg(i) >= sizeT + 1))
for (a, b), v in E.items(): sol.add(z3.Implies(z3.And(s[a], s[b]), z3.Not(v)))
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
def J(x, y):
    # Lemma-J (or E0) join between x and y (as vertices, membership not checked)
    if (y - x) % N == 1 or (x - y) % N == 1: return z3.BoolVal(True)
    terms = []
    for (p, q) in ((x, y), (y, x)):
        u = q
        while u != p:
            terms.append(z3.And(adj(q - 1, u), adj(p + 1, u + 1))); u = (u + 1) % N
    return z3.Or(terms)
# bad for S
for x in range(N):
    for y in range(x + 1, N):
        sol.add(z3.Not(z3.And(s[x], s[y], A[x] != A[y], J(x, y))))
# t joined to some A-vertex and some B-vertex (vertices of S)
sol.add(z3.Or([z3.And(s[x], A[x], J(tpos, x)) for x in range(N) if x != tpos]))
sol.add(z3.Or([z3.And(s[x], z3.Not(A[x]), J(tpos, x)) for x in range(N) if x != tpos]))
r = sol.check(); print('N', N, 'mode', mode, r, flush=True)
if r == z3.sat:
    m = sol.model()
    lab = ''.join(('A' if z3.is_true(m.eval(A[i])) else 'B') if z3.is_true(m.eval(s[i])) else 'T' for i in range(N))
    print('pattern', lab, ' t =', tpos)
