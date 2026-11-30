"""Full-Dirac-style model with S-S chords allowed; flexible degree requirements.
Usage: fdmodel.py N smin Treq Sreq [mint] [extra]
  Treq in {all, ends, none, transall}: which T-vertices need d >= (N+1)/2 (N odd) / N/2+1 (N even)
  Sreq in {all, none, runends, interior}: which S-vertices need d >= h-1
  mint: min number of transition blocks (default 2)"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); smin = int(sys.argv[2]); Treq = sys.argv[3]; Sreq = sys.argv[4]
mint = int(sys.argv[5]) if len(sys.argv) > 5 else 2
h = (N + 2) // 2
M = Model(N, ss_chords=True); sol = M.sol; s = M.s; A = M.A
sol.add(z3.PbGe([(x, 1) for x in s], smin))
Lc = [z3.Bool('Lc_%d' % i) for i in range(N)]; Rc = [z3.Bool('Rc_%d' % i) for i in range(N)]
for i in range(N):
    p = (i - 1) % N; q = (i + 1) % N
    sol.add(Lc[i] == z3.If(s[p], A[p], Lc[p])); sol.add(Rc[i] == z3.If(s[q], A[q], Rc[q]))
trans = [z3.And(z3.Not(s[i]), Lc[i] != Rc[i]) for i in range(N)]
lend = [z3.And(trans[i], s[(i - 1) % N]) for i in range(N)]
rend = [z3.And(trans[i], s[(i + 1) % N]) for i in range(N)]
sol.add(z3.PbGe([(st, 1) for st in lend], mint))
for i in range(N):
    p = (i - 1) % N; q = (i + 1) % N
    Tc = {'all': z3.Not(s[i]), 'ends': z3.Or(lend[i], rend[i]), 'none': z3.BoolVal(False), 'transall': trans[i]}[Treq]
    Sc = {'all': s[i], 'none': z3.BoolVal(False), 'runends': z3.And(s[i], z3.Or(z3.Not(s[p]), z3.Not(s[q]))),
          'interior': z3.And(s[i], s[p], s[q])}[Sreq]
    sol.add(z3.Implies(Tc, z3.PbGe(M.nbrs(i), h)))
    sol.add(z3.Implies(Sc, z3.PbGe(M.nbrs(i), h - 1)))
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); r = sol.check()
print('N', N, 'smin', smin, 'T:', Treq, 'S:', Sreq, 'mint', mint, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb)
    print('S-degrees:', {i: len(nb[i]) for i in range(N) if lab[i] != 'T'})
