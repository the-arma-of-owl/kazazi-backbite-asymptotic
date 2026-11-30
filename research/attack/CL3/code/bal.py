"""z3: bad configurations (no Lemma-J join across A/B) with |S| fixed.
Usage: bal.py N sizeS K [extra]
 degree condition: d(t) >= tau+1+K for every t in T (tau = N - sizeS).
 extra options (comma separated): 'relax1' = one T-vertex may have degree one less;
   'jonly_ends' = only joins with x+1, y-1 in T; 'Bonly' = only B-joins; 'Jself' = only pairs at the same transition block
"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); sS = int(sys.argv[2]); K = int(sys.argv[3])
extra = sys.argv[4].split(',') if len(sys.argv) > 4 else []
tau = N - sS
M = Model(N)
sol = M.sol
sol.add(z3.PbEq([(x, 1) for x in M.s], sS))
relax = [z3.Bool('r_%d' % i) for i in range(N)]
if 'relax1' in extra:
    sol.add(z3.PbLe([(r, 1) for r in relax], int(__import__("os").environ.get("NRELAX","1"))))
for i in range(N):
    need = tau + 1 + K
    if 'relax1' in extra:
        sol.add(z3.Or(M.s[i], z3.If(relax[i], z3.PbGe(M.nbrs(i), need - 1), z3.PbGe(M.nbrs(i), need))))
    else:
        sol.add(z3.Or(M.s[i], z3.PbGe(M.nbrs(i), need)))
M.runs_and_nontrivial()
fam = 'B' if 'Bonly' in extra else 'J'
M.joins(fam=fam)
t0 = time.time()
r = sol.check()
print('N', N, '|S|', sS, 'tau', tau, 'K', K, extra, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model())
    show(lab, nb)
