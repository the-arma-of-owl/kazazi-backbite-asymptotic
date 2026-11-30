"""Full Dirac (T >= h, S >= h-1 in G', |S| >= h, S-S chords allowed), Lemma J bad.  Extra structural requirement:
  'run3' : some S-run of length >= 3;   'interiorS': some S-vertex with both C-neighbours in S (same as run3)
  'run2' : some S-run of length >= 2;   'block3': some transition block of length >= 3
Usage: fdruns.py N req [Sreq: all|interior|none]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); req = sys.argv[2]; Sreq = sys.argv[3] if len(sys.argv) > 3 else 'all'
h = (N + 2) // 2
M = Model(N, ss_chords=True); sol = M.sol; s = M.s; A = M.A
sol.add(z3.PbGe([(x, 1) for x in s], h))
for i in range(N):
    p = (i - 1) % N; q = (i + 1) % N
    sol.add(z3.Implies(z3.Not(s[i]), z3.PbGe(M.nbrs(i), h)))
    Sc = {'all': s[i], 'interior': z3.And(s[i], s[p], s[q]), 'none': z3.BoolVal(False)}[Sreq]
    sol.add(z3.Implies(Sc, z3.PbGe(M.nbrs(i), h - 1)))
if req == 'run3':
    sol.add(z3.Or([z3.And(s[i], s[(i + 1) % N], s[(i + 2) % N]) for i in range(N)]))
elif req == 'run2':
    sol.add(z3.Or([z3.And(s[i], s[(i + 1) % N]) for i in range(N)]))
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); r = sol.check()
print('N', N, 'full Dirac', 'S:', Sreq, 'req', req, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb)
