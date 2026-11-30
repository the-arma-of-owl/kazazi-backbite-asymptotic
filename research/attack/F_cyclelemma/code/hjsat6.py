"""Is a transition block of size exactly M always jumpable? Fix: positions 1..M are T, position 0 in A (x0),
position M+1 in B (y0). Everything else free. Full hypothesis (T-deg>=h, |S|>=h, S-deg free, no S-S chords).
Constraint family: fam=all (all joins) or fam=block (only joins whose crossing edge lies in [x0, y0], i.e. u in 0..M)."""
import sys, z3
N = int(sys.argv[1]); M = int(sys.argv[2]); fam = sys.argv[3] if len(sys.argv) > 3 else 'all'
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
for i in range(N):
    sol.add(z3.Or(s[i], z3.PbGe([(adj(i, j), 1) for j in range(N) if j != i], h)))
sol.add(z3.PbGe([(x, 1) for x in s], h))
for (a, b), v in E.items(): sol.add(z3.Implies(z3.And(s[a], s[b]), z3.Not(v)))
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
sol.add(s[0], A[0], s[M + 1], z3.Not(A[M + 1]))
for i in range(1, M + 1): sol.add(z3.Not(s[i]))
for x in range(N):
    for y in range(N):
        if x == y or y == (x + 1) % N: continue
        diff = z3.And(s[x], s[y], A[x] != A[y]); u = y
        while u != x:
            if fam == 'all' or (0 <= u <= M):
                sol.add(z3.Not(z3.And(diff, adj(y - 1, u), adj(x + 1, u + 1))))
            u = (u + 1) % N
r = sol.check(); print('N', N, 'M', M, 'fam', fam, r, flush=True)
if r == z3.sat:
    m = sol.model()
    lab = ''.join(('A' if z3.is_true(m.eval(A[i])) else 'B') if z3.is_true(m.eval(s[i])) else 'T' for i in range(N))
    print('pattern', lab)
