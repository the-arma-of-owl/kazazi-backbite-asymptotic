"""General CEGAR (free pattern): bad configuration for Lemma J (encoded) + MJ (lazy).  Hypothesis:
  star : d(t) + |S| >= N + 1 on T  (Ore at b)          dirac: T >= h, |S| >= h (no S-degree)
  full : T >= h, S >= h-1, |S| >= h, S-S chords allowed  star0: (star) with S-S chords allowed
Usage: cegar_gen.py N hyp [kmax] [maxiter]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
from mjlib import cross_mj
N = int(sys.argv[1]); hyp = sys.argv[2]; kmax = int(sys.argv[3]) if len(sys.argv) > 3 else 99
maxiter = int(sys.argv[4]) if len(sys.argv) > 4 else 100000
h = (N + 2) // 2
M = Model(N, ss_chords=(hyp in ('full', 'star0'))); sol = M.sol; s = M.s; A = M.A
sizeS = z3.Sum([z3.If(x, 1, 0) for x in s])
for i in range(N):
    d = z3.Sum([z3.If(M.adj(i, j), 1, 0) for j in range(N) if j != i])
    if hyp in ('star', 'star0'): sol.add(z3.Or(s[i], d + sizeS >= N + 1))
    elif hyp in ('dirac', 'full'): sol.add(z3.Or(s[i], d >= h))
    if hyp == 'full': sol.add(z3.Or(z3.Not(s[i]), d >= h - 1))
if hyp in ('dirac', 'full'): sol.add(sizeS >= h)
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); it = 0
while True:
    r = sol.check(); it += 1
    if r != z3.sat:
        print('N', N, hyp, 'kmax', kmax, 'RESULT', r, 'iterations', it, '%.1fs' % (time.time() - t0), flush=True); break
    m = sol.model()
    lab, nb = M.decode(m)
    Aj = [[(j in nb[i]) for j in range(N)] for i in range(N)]
    adjf = lambda p, q: Aj[p % N][q % N]
    cj = cross_mj(N, adjf, lab, kmax)
    if not cj:
        print('N', N, hyp, 'kmax', kmax, 'RESULT bad for J+MJ after', it, 'iterations', '%.1fs' % (time.time() - t0), flush=True)
        show(lab, nb); break
    x, y, cert = cj[0]
    lits = [s[x], s[y], A[x] != A[y]]
    for (p, q, u) in cert:
        lits.append(M.adj(q, u)); lits.append(M.adj(p, u + 1))
    sol.add(z3.Not(z3.And(lits)))
    if it % 200 == 0: print('  iter', it, '%.1fs' % (time.time() - t0), flush=True)
    if it >= maxiter: print('N', N, hyp, 'unknown (maxiter)'); break
