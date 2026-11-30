"""Is T forced to be independent in bad configurations?  |S| free, |S| >= smin, d(t) >= dmin on T.
Usage: tind.py N dmin smin [mode]   mode Tnotind | block2 | chordTT (a T-T chord that is not a C-edge)"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); dmin = int(sys.argv[2]); smin = int(sys.argv[3])
mode = sys.argv[4] if len(sys.argv) > 4 else 'Tnotind'
M = Model(N); sol = M.sol
sol.add(z3.PbGe([(x, 1) for x in M.s], smin))
for i in range(N):
    sol.add(z3.Or(M.s[i], z3.PbGe(M.nbrs(i), dmin)))
if mode == 'Tnotind':
    sol.add(z3.Or([z3.And(z3.Not(M.s[i]), z3.Not(M.s[j]), M.adj(i, j)) for i in range(N) for j in range(i + 1, N)]))
elif mode == 'block2':
    sol.add(z3.Or([z3.And(z3.Not(M.s[i]), z3.Not(M.s[(i + 1) % N])) for i in range(N)]))
elif mode == 'chordTT':
    sol.add(z3.Or([z3.And(z3.Not(M.s[i]), z3.Not(M.s[j]), M.adj(i, j)) for i in range(N) for j in range(i + 2, N) if (j - i) % N not in (1, N - 1)]))
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); r = sol.check()
print('N', N, 'dmin', dmin, 'smin', smin, mode, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb)
