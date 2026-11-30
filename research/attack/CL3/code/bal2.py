"""z3: bad configurations with |S| fixed, with an AVERAGE degree condition on T.
Usage: bal2.py N sizeS deficit [minK]
  sum_{t in T} d(t) >= tau*(tau+1) - deficit ; each d(t) >= tau+1+minK (minK default -1, i.e. d >= tau)
"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); sS = int(sys.argv[2]); deficit = int(sys.argv[3])
minK = int(sys.argv[4]) if len(sys.argv) > 4 else -1
tau = N - sS
M = Model(N); sol = M.sol
sol.add(z3.PbEq([(x, 1) for x in M.s], sS))
terms = []
for i in range(N):
    sol.add(z3.Or(M.s[i], z3.PbGe(M.nbrs(i), tau + 1 + minK)))
    for j in range(N):
        if j != i:
            terms.append(z3.If(z3.And(z3.Not(M.s[i]), M.adj(i, j)), 1, 0))
sol.add(z3.Sum(terms) >= tau * (tau + 1) - deficit)
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); r = sol.check()
print('N', N, '|S|', sS, 'tau', tau, 'deficit', deficit, 'minK', minK, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb)
