"""Fixed pattern, FULL Dirac on G = G' + b: T-degrees >= h, S-degrees (in G') >= h-1, where h = ceil((N+1)/2);
S-S chords allowed.  Lemma-J bad.  Usage: patfull.py PATTERN [extra_fam] [outfile]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
pat = sys.argv[1]; fam = sys.argv[2] if len(sys.argv) > 2 else 'J'; out = sys.argv[3] if len(sys.argv) > 3 else None
N = len(pat); S = [c != 'T' for c in pat]; h = (N + 2) // 2
E = {}
def adj(p, q):
    p %= N; q %= N
    if p == q: return z3.BoolVal(False)
    if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
    a, b = min(p, q), max(p, q)
    if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
    return E[(a, b)]
sol = z3.Solver()
add_bad_constraints(sol, pat, adj, fam)
for t in range(N):
    need = h if not S[t] else h - 1
    sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], need))
t0 = time.time(); r = sol.check()
print(pat, 'N', N, 'n', N + 1, 'h', h, 'full Dirac, fam', fam, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    m = sol.model()
    nb = {i: [j for j in range(N) if j != i and z3.is_true(m.eval(adj(i, j)))] for i in range(N)}
    import check
    print('is_bad:', check.is_bad(pat, nb), 'components:', len(check.components(pat, nb)))
    print('min deg T', min(len(nb[t]) for t in range(N) if not S[t]), 'min deg S (in G\')', min(len(nb[s]) for s in range(N) if S[s]))
    if out:
        n = N + 1; rows = []
        for i in range(n):
            row = ''
            for j in range(n):
                if i == N and j < N: row += '1' if S[j] else '0'
                elif j == N and i < N: row += '1' if S[i] else '0'
                elif i < N and j < N: row += '1' if j in nb[i] else '0'
                else: row += '0'
            rows.append(row)
        open(out, 'w').write('%d\n' % n + '\n'.join(rows) + '\n'); print('saved', out)
