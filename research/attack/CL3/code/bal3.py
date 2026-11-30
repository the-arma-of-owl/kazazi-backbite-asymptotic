"""Balanced bad configurations with min T-degree >= tau + minK + 1 and T NOT independent (some T-T adjacency).
Usage: bal3.py N sizeS minK [mode]  mode: 'Tnotind' (default) | 'block2' (some consecutive T,T on C)"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); sS = int(sys.argv[2]); minK = int(sys.argv[3])
mode = sys.argv[4] if len(sys.argv) > 4 else 'Tnotind'
tau = N - sS
M = Model(N); sol = M.sol
sol.add(z3.PbEq([(x, 1) for x in M.s], sS))
for i in range(N):
    sol.add(z3.Or(M.s[i], z3.PbGe(M.nbrs(i), tau + 1 + minK)))
if mode == 'Tnotind':
    sol.add(z3.Or([z3.And(z3.Not(M.s[i]), z3.Not(M.s[j]), M.adj(i, j)) for i in range(N) for j in range(i + 1, N)]))
elif mode == 'block2':
    sol.add(z3.Or([z3.And(z3.Not(M.s[i]), z3.Not(M.s[(i + 1) % N])) for i in range(N)]))
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); r = sol.check()
print('N', N, '|S|', sS, 'tau', tau, 'minK', minK, mode, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb)
