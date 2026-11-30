"""Which T-vertices need the degree bound?  N, dmin, smin; 'who' in
  ends   : only T-vertices with an S-neighbour on C (block ends)
  tends  : only ends of TRANSITION blocks (the S-vertices bounding the block have different classes)
  all    : all T
Usage: ends.py N dmin smin who"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); dmin = int(sys.argv[2]); smin = int(sys.argv[3]); who = sys.argv[4]
M = Model(N); sol = M.sol; s = M.s; A = M.A
sol.add(z3.PbGe([(x, 1) for x in s], smin))
# left/right bounding S vertex classes of the T-block containing i: encode via auxiliary vars
# Lclass[i]: class of the nearest S vertex before i; Rclass[i]: class of nearest S vertex after i
Lc = [z3.Bool('Lc_%d' % i) for i in range(N)]; Rc = [z3.Bool('Rc_%d' % i) for i in range(N)]
for i in range(N):
    p = (i - 1) % N; q = (i + 1) % N
    sol.add(Lc[i] == z3.If(s[p], A[p], Lc[p]))
    sol.add(Rc[i] == z3.If(s[q], A[q], Rc[q]))
for i in range(N):
    p = (i - 1) % N; q = (i + 1) % N
    if who == 'all': cond = z3.Not(s[i])
    elif who == 'ends': cond = z3.And(z3.Not(s[i]), z3.Or(s[p], s[q]))
    elif who == 'tends': cond = z3.And(z3.Not(s[i]), z3.Or(s[p], s[q]), Lc[i] != Rc[i])
    elif who == 'trans': cond = z3.And(z3.Not(s[i]), Lc[i] != Rc[i])
    sol.add(z3.Implies(cond, z3.PbGe(M.nbrs(i), dmin)))
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); r = sol.check()
print('N', N, 'dmin', dmin, 'smin', smin, who, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb)
