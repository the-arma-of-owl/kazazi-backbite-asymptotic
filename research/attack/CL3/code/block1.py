"""'Lemma 1 for blocks' test: free configuration, J encoded + MJ lazy (CEGAR); one transition block W = {1..m}
(0 in A, m+1 in B), every vertex of W has d >= tau + 1 + K (STAR on W only); no other degree conditions.
Optional |S| lower bound.  Usage: block1.py N m [K] [smin] [kmax]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
from mjlib import cross_mj
N = int(sys.argv[1]); m = int(sys.argv[2]); K = int(sys.argv[3]) if len(sys.argv) > 3 else 0
smin = int(sys.argv[4]) if len(sys.argv) > 4 else 0; kmax = int(sys.argv[5]) if len(sys.argv) > 5 else 99
M = Model(N); sol = M.sol; s = M.s; A = M.A
sizeS = z3.Sum([z3.If(x, 1, 0) for x in s])
sol.add(sizeS >= smin)
sol.add(s[0], A[0], s[m + 1], z3.Not(A[m + 1]))
for i in range(1, m + 1): sol.add(z3.Not(s[i]))
import os as _os
_who = _os.environ.get('WHO')
_set = list(range(1, m + 1)) if not _who else [int(v) for v in _who.split(',')]
for i in _set:
    d = z3.Sum([z3.If(M.adj(i, j), 1, 0) for j in range(N) if j != i])
    sol.add(d + sizeS >= N + 1 + K)
for i in range(N):
    sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
Lc = [z3.Bool('Lc_%d' % i) for i in range(N)]; Rc = [z3.Bool('Rc_%d' % i) for i in range(N)]
for i in range(N):
    p_ = (i - 1) % N; q_ = (i + 1) % N
    sol.add(Lc[i] == z3.If(s[p_], A[p_], Lc[p_])); sol.add(Rc[i] == z3.If(s[q_], A[q_], Rc[q_]))
import os
if os.environ.get('NOSINGLE'):
    for i in range(N):
        sol.add(z3.Not(z3.And(z3.Not(s[i]), s[(i - 1) % N], s[(i + 1) % N], A[(i - 1) % N] != A[(i + 1) % N])))
if os.environ.get('STARALL'):
    for i in range(N):
        d = z3.Sum([z3.If(M.adj(i, j), 1, 0) for j in range(N) if j != i])
        sol.add(z3.Or(s[i], d + sizeS >= N + 1 + int(os.environ.get('STARALL'))))
M.joins(fam='J')
t0 = time.time(); it = 0
while True:
    r = sol.check(); it += 1
    if r != z3.sat:
        print('N', N, 'm', m, 'K', K, 'smin', smin, 'RESULT', r, 'iter', it, '%.1fs' % (time.time() - t0), flush=True); break
    mm = sol.model(); lab, nb = M.decode(mm)
    Aj = [[(j in nb[i]) for j in range(N)] for i in range(N)]
    cj = cross_mj(N, lambda p, q: Aj[p % N][q % N], lab, kmax)
    if not cj:
        print('N', N, 'm', m, 'K', K, 'RESULT SAT (bad for J+MJ) iter', it, '%.1fs' % (time.time() - t0), flush=True)
        show(lab, nb); break
    x, y, cert = cj[0]
    lits = [s[x], s[y], A[x] != A[y]] + [M.adj(q, u) for (p, q, u) in cert] + [M.adj(p, u + 1) for (p, q, u) in cert]
    sol.add(z3.Not(z3.And(lits)))
