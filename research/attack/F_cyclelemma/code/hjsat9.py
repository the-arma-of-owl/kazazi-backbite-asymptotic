"""(STAR) hypothesis; restrict T-blocks to length <= L; family: 'B' (B-joins only: u=y or u=x-1) or 'J' (all Lemma J).
Optional: Tind = T independent (no T-T chords)."""
import sys, z3
N = int(sys.argv[1]); L = int(sys.argv[2]); fam = sys.argv[3]; opt = sys.argv[4] if len(sys.argv) > 4 else ''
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
    sol.add(z3.Or(s[i], d + sizeS >= N + 1))
for (a, b), v in E.items():
    sol.add(z3.Implies(z3.And(s[a], s[b]), z3.Not(v)))
    if 'Tind' in opt: sol.add(z3.Implies(z3.And(z3.Not(s[a]), z3.Not(s[b])), z3.Not(v)))
# block length <= L: any L+1 consecutive vertices contain an S-vertex
for i in range(N): sol.add(z3.Or([s[(i + k) % N] for k in range(L + 1)]))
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
r = sol.check(); print('N', N, 'L', L, 'fam', fam, opt, r, flush=True)
if r == z3.sat:
    m = sol.model()
    lab = ''.join(('A' if z3.is_true(m.eval(A[i])) else 'B') if z3.is_true(m.eval(s[i])) else 'T' for i in range(N))
    print('pattern', lab)
    for i in range(N):
        if lab[i] == 'T':
            nb = [j for j in range(N) if j != i and z3.is_true(m.eval(adj(i, j)))]
            print('  T', i, 'deg', len(nb), 'N', ''.join(lab[j] if j in nb else '.' for j in range(N)))
