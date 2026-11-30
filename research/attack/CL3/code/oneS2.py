"""Weak model: T-ends d >= h (or all T), |S| >= h, Lemma J bad, S-S chords allowed; require an S-vertex v0 = 0 that is
interior to its run (N-1, 0, 1 in S) with d(v0) >= h-1 (no other S-degree bounds).  Usage: oneS.py N Twho [mint]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); Twho = sys.argv[2]; mint = int(sys.argv[3]) if len(sys.argv) > 3 else 2
h = (N + 2) // 2
M = Model(N, ss_chords=True); sol = M.sol; s = M.s; A = M.A
sol.add(z3.PbGe([(x, 1) for x in s], h))
Lc = [z3.Bool('Lc_%d' % i) for i in range(N)]; Rc = [z3.Bool('Rc_%d' % i) for i in range(N)]
for i in range(N):
    p = (i - 1) % N; q = (i + 1) % N
    sol.add(Lc[i] == z3.If(s[p], A[p], Lc[p])); sol.add(Rc[i] == z3.If(s[q], A[q], Rc[q]))
trans = [z3.And(z3.Not(s[i]), Lc[i] != Rc[i]) for i in range(N)]
lend = [z3.And(trans[i], s[(i - 1) % N]) for i in range(N)]
rend = [z3.And(trans[i], s[(i + 1) % N]) for i in range(N)]
sol.add(z3.PbGe([(st, 1) for st in lend], mint))
for i in range(N):
    Tc = {'all': z3.Not(s[i]), 'ends': z3.Or(lend[i], rend[i]), 'trans': trans[i]}[Twho]
    sol.add(z3.Implies(Tc, z3.PbGe(M.nbrs(i), h)))
sol.add(s[N - 1], s[0], s[1])
sol.add(z3.PbGe(M.nbrs(0), h - 1))
# symmetry breaking in runs_and_nontrivial puts s[0], A[0]
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); r = sol.check()
print('N', N, 'T:', Twho, 'one interior S vertex of degree >= h-1', 'mint', mint, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb); print('d(0) =', len(nb[0]))
