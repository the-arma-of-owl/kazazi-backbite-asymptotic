"""Like ends.py but require at least `mint` transition blocks.  Usage: ends2.py N dmin smin who mint"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); dmin = int(sys.argv[2]); smin = int(sys.argv[3]); who = sys.argv[4]; mint = int(sys.argv[5])
M = Model(N); sol = M.sol; s = M.s; A = M.A
sol.add(z3.PbGe([(x, 1) for x in s], smin))
Lc = [z3.Bool('Lc_%d' % i) for i in range(N)]; Rc = [z3.Bool('Rc_%d' % i) for i in range(N)]
for i in range(N):
    p = (i - 1) % N; q = (i + 1) % N
    sol.add(Lc[i] == z3.If(s[p], A[p], Lc[p]))
    sol.add(Rc[i] == z3.If(s[q], A[q], Rc[q]))
# transition starts: T-vertex i with s[i-1] and Lc[i] != Rc[i]
starts = [z3.And(z3.Not(s[i]), s[(i - 1) % N], Lc[i] != Rc[i]) for i in range(N)]
sol.add(z3.PbGe([(st, 1) for st in starts], mint))
for i in range(N):
    p = (i - 1) % N; q = (i + 1) % N
    if who == 'all': cond = z3.Not(s[i])
    elif who == 'ends': cond = z3.And(z3.Not(s[i]), z3.Or(s[p], s[q]))
    elif who == 'tends': cond = z3.And(z3.Not(s[i]), z3.Or(s[p], s[q]), Lc[i] != Rc[i])
    elif who == 'trans': cond = z3.And(z3.Not(s[i]), Lc[i] != Rc[i])
    sol.add(z3.Implies(cond, z3.PbGe(M.nbrs(i), dmin)))
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); r = sol.check()
print('N', N, 'dmin', dmin, 'smin', smin, who, 'mintrans', mint, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb)
