"""(S-int) test: bad configuration (Lemma J), S-S chords allowed, |S| >= smin, T-degree hypothesis 'thyp'
(star: d >= tau+1; dirac: d >= h; ends-dirac), and vertex 0 interior S (N-1,0,1 in S) with d(0) >= D.
Usage: sint.py N thyp smin D"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); thyp = sys.argv[2]; smin = int(sys.argv[3]); D = int(sys.argv[4])
h = (N + 2) // 2
M = Model(N, ss_chords=True); sol = M.sol; s = M.s; A = M.A
sizeS = z3.Sum([z3.If(x, 1, 0) for x in s])
sol.add(sizeS >= smin)
for i in range(N):
    d = z3.Sum([z3.If(M.adj(i, j), 1, 0) for j in range(N) if j != i])
    if thyp == 'star':
        sol.add(z3.Or(s[i], d + sizeS >= N + 1))
    elif thyp == 'dirac':
        sol.add(z3.Or(s[i], d >= h))
sol.add(s[N - 1], s[0], s[1])
sol.add(z3.PbGe(M.nbrs(0), D))
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); r = sol.check()
print('N', N, thyp, 'smin', smin, 'interior S vertex 0 with d >=', D, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb); print('d(0) =', len(nb[0]))
