"""Dirac hypothesis (T-deg>=h, |S|>=h, S-deg free, no S-S chords). All T-blocks have length exactly M (or <= M with 'le').
Family: B (B-joins only) / J (all)."""
import sys, z3
N = int(sys.argv[1]); M = int(sys.argv[2]); fam = sys.argv[3]; opt = sys.argv[4] if len(sys.argv) > 4 else ''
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
for i in range(N): sol.add(z3.Or(s[i], z3.PbGe([(adj(i, j), 1) for j in range(N) if j != i], h)))
sol.add(z3.PbGe([(x, 1) for x in s], h))
for (a, b), v in E.items(): sol.add(z3.Implies(z3.And(s[a], s[b]), z3.Not(v)))
# blocks: every maximal T-run has length exactly M (or <= M)
for i in range(N):
    # if i in S and i+1 in T then i+1..i+M in T and i+M+1 in S  (exactly M)
    start = z3.And(s[i], z3.Not(s[(i + 1) % N]))
    if 'le' in opt:
        sol.add(z3.Or([s[(i + k) % N] for k in range(M + 1)]))
    else:
        sol.add(z3.Implies(start, z3.And([z3.Not(s[(i + k) % N]) for k in range(1, M + 1)] + [s[(i + M + 1) % N]])))
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
for x in range(N):
    for y in range(N):
        if x == y or y == (x + 1) % N: continue
        diff = z3.And(s[x], s[y], A[x] != A[y]); u = y
        while u != x:
            if fam == 'J' or u == y or (u + 1) % N == x:
                sol.add(z3.Not(z3.And(diff, adj(y - 1, u), adj(x + 1, u + 1))))
            u = (u + 1) % N
sol.add(z3.Or([z3.And(s[i], A[i]) for i in range(N)])); sol.add(z3.Or([z3.And(s[i], z3.Not(A[i])) for i in range(N)]))
sol.add(s[0], A[0])
r = sol.check(); print('N', N, 'M', M, opt, 'fam', fam, r, flush=True)
if r == z3.sat:
    m = sol.model()
    lab = ''.join(('A' if z3.is_true(m.eval(A[i])) else 'B') if z3.is_true(m.eval(s[i])) else 'T' for i in range(N))
    print('pattern', lab)
