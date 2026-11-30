"""Local test: fix an A->B transition block W = [1..m] (0 in A, m+1 in B).  Degree conditions:
d(t) >= tau + 1 + KW for t in W; d(t) >= tau + 1 + KO for other T-vertices (KO = 'none' -> no condition).
Full Lemma J (or family).  Usage: exp3_local.py N m KW KO [maxsol] [opts]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); m = int(sys.argv[2]); KW = int(sys.argv[3]); KO = sys.argv[4]
maxsol = int(sys.argv[5]) if len(sys.argv) > 5 else 1
opts = sys.argv[6] if len(sys.argv) > 6 else ''
M = Model(N)
W = list(range(1, m + 1))
M.sol.add(M.s[0], M.A[0], M.s[m + 1], z3.Not(M.A[m + 1]))
for i in W:
    M.sol.add(z3.Not(M.s[i]))
M.star(K=KW, only=set(W), lowdeg=('lowdeg' in opts))
if KO != 'none':
    M.star(K=int(KO), only=set(range(N)) - set(W), lowdeg=('lowdeg' in opts))
M.runs_and_nontrivial(sym=False)
M.joins('B' if 'fam=B' in opts else 'J')
t0 = time.time(); cnt = 0
while cnt < maxsol:
    r = M.sol.check()
    print('N', N, 'm', m, 'KW', KW, 'KO', KO, opts, r, 'time %.1f' % (time.time() - t0), flush=True)
    if r != z3.sat:
        break
    mm = M.sol.model(); lab, nb = M.decode(mm); show(lab, nb); cnt += 1
    M.sol.add(z3.Or([M.s[i] != (lab[i] != 'T') for i in range(N)] +
                    [z3.And(M.s[i], M.A[i] != (lab[i] == 'A')) for i in range(N) if lab[i] != 'T']))
