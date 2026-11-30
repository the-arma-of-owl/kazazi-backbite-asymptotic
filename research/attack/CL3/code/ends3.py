"""(E4) near-misses: >= mint transitions, every transition END has d >= dmin except at most R ends with d >= dmin-1.
Optionally require some transition block of length >= L (minlong).  Usage: ends3.py N dmin smin mint R [minlong]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); dmin = int(sys.argv[2]); smin = int(sys.argv[3]); mint = int(sys.argv[4]); R = int(sys.argv[5])
minlong = int(sys.argv[6]) if len(sys.argv) > 6 else 0
M = Model(N); sol = M.sol; s = M.s; A = M.A
sol.add(z3.PbGe([(x, 1) for x in s], smin))
Lc = [z3.Bool('Lc_%d' % i) for i in range(N)]; Rc = [z3.Bool('Rc_%d' % i) for i in range(N)]
for i in range(N):
    p = (i - 1) % N; q = (i + 1) % N
    sol.add(Lc[i] == z3.If(s[p], A[p], Lc[p])); sol.add(Rc[i] == z3.If(s[q], A[q], Rc[q]))
trans = [z3.And(z3.Not(s[i]), Lc[i] != Rc[i]) for i in range(N)]
lend = [z3.And(trans[i], s[(i - 1) % N]) for i in range(N)]
rend = [z3.And(trans[i], s[(i + 1) % N]) for i in range(N)]
sol.add(z3.PbGe([(st, 1) for st in lend], mint))
rl = [z3.Bool('rl_%d' % i) for i in range(N)]
sol.add(z3.PbLe([(x, 1) for x in rl], R))
for i in range(N):
    sol.add(z3.Implies(z3.Or(lend[i], rend[i]), z3.If(rl[i], z3.PbGe(M.nbrs(i), dmin - 1), z3.PbGe(M.nbrs(i), dmin))))
if minlong >= 3:
    # some transition block with >= minlong vertices: lend at i and trans at i..i+minlong-1
    sol.add(z3.Or([z3.And([lend[i]] + [trans[(i + j) % N] for j in range(minlong)]) for i in range(N)]))
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); r = sol.check()
print('N', N, 'dmin', dmin, 'smin', smin, 'mint', mint, 'R', R, 'minlong', minlong, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb)
