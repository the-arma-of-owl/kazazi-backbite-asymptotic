"""General z3 model (all patterns) under Dirac-type hypotheses on G' = G - b:
   T-degree >= dT, |S| >= sS (no condition on S-degrees, no S-S chords).  Family J (default) or J+Jp2+Jm2.
   Usage: exp7_dirac.py N dT sS [fam] [maxsol]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); dT = int(sys.argv[2]); sS = int(sys.argv[3]); fam = sys.argv[4] if len(sys.argv) > 4 else 'J'
maxsol = int(sys.argv[5]) if len(sys.argv) > 5 else 1
M = Model(N); s = M.s; A = M.A
for i in range(N):
    M.sol.add(z3.Or(s[i], z3.PbGe(M.nbrs(i), dT)))
M.sol.add(z3.PbGe([(x, 1) for x in s], sS))
M.runs_and_nontrivial()
M.joins('J')
if 'Jp2' in fam or 'Jm2' in fam:
    for x in range(N):
        for y in range(N):
            if x == y: continue
            diff = z3.And(s[x], s[y], A[x] != A[y])
            if 'Jp2' in fam and x not in ((y + 1) % N, (y + 2) % N):
                M.sol.add(z3.Not(z3.And(diff, M.adj(x + 1, y + 2), M.adj(y + 1, y + 3))))
            if 'Jm2' in fam and x not in ((y - 1) % N, (y - 2) % N):
                M.sol.add(z3.Not(z3.And(diff, M.adj(x - 1, y - 2), M.adj(y - 1, y - 3))))
t0 = time.time(); cnt = 0
while cnt < maxsol:
    r = M.sol.check()
    print('N', N, 'dT', dT, 'sS', sS, fam, r, '%.1fs' % (time.time() - t0), flush=True)
    if r != z3.sat: break
    lab, nb = M.decode(M.sol.model()); show(lab, nb); cnt += 1
    M.sol.add(z3.Or([M.s[i] != (lab[i] != 'T') for i in range(N)] +
                    [z3.And(M.s[i], M.A[i] != (lab[i] == 'A')) for i in range(N) if lab[i] != 'T']))
