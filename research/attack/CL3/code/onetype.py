"""Degree bounds only on the vertices of transition blocks of ONE type (B->A, i.e. preceded by B and followed by A).
Usage: onetype.py N dmin smin mint [ends|all]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); dmin = int(sys.argv[2]); smin = int(sys.argv[3]); mint = int(sys.argv[4]); who = sys.argv[5] if len(sys.argv) > 5 else 'all'
M = Model(N); sol = M.sol; s = M.s; A = M.A
sol.add(z3.PbGe([(x, 1) for x in s], smin))
Lc = [z3.Bool('Lc_%d' % i) for i in range(N)]; Rc = [z3.Bool('Rc_%d' % i) for i in range(N)]
for i in range(N):
    p = (i - 1) % N; q = (i + 1) % N
    sol.add(Lc[i] == z3.If(s[p], A[p], Lc[p])); sol.add(Rc[i] == z3.If(s[q], A[q], Rc[q]))
ba = [z3.And(z3.Not(s[i]), z3.Not(Lc[i]), Rc[i]) for i in range(N)]   # preceded by B (Lc false), followed by A
trans = [z3.And(z3.Not(s[i]), Lc[i] != Rc[i]) for i in range(N)]
lend = [z3.And(trans[i], s[(i - 1) % N]) for i in range(N)]
sol.add(z3.PbGe([(st, 1) for st in lend], mint))
for i in range(N):
    cond = ba[i] if who == 'all' else z3.And(ba[i], z3.Or(s[(i - 1) % N], s[(i + 1) % N]))
    sol.add(z3.Implies(cond, z3.PbGe(M.nbrs(i), dmin)))
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); r = sol.check()
print('N', N, 'dmin', dmin, 'smin', smin, 'mint', mint, 'BtoA-only', who, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb)
