"""Near-violations of (TIF): |S| >= smin, d(t) >= dmin on T except at most R vertices with d >= dmin-1,
T not independent.  Usage: tind2.py N dmin smin R [mode]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); dmin = int(sys.argv[2]); smin = int(sys.argv[3]); R = int(sys.argv[4])
mode = sys.argv[5] if len(sys.argv) > 5 else 'Tnotind'
M = Model(N); sol = M.sol
sol.add(z3.PbGe([(x, 1) for x in M.s], smin))
rl = [z3.Bool('r_%d' % i) for i in range(N)]
sol.add(z3.PbLe([(r, 1) for r in rl], R))
for i in range(N):
    sol.add(z3.Or(M.s[i], z3.If(rl[i], z3.PbGe(M.nbrs(i), dmin - 1), z3.PbGe(M.nbrs(i), dmin))))
if mode == 'Tnotind':
    sol.add(z3.Or([z3.And(z3.Not(M.s[i]), z3.Not(M.s[j]), M.adj(i, j)) for i in range(N) for j in range(i + 1, N)]))
elif mode == 'block2':
    sol.add(z3.Or([z3.And(z3.Not(M.s[i]), z3.Not(M.s[(i + 1) % N])) for i in range(N)]))
elif mode == 'chordTT':
    sol.add(z3.Or([z3.And(z3.Not(M.s[i]), z3.Not(M.s[j]), M.adj(i, j)) for i in range(N) for j in range(i + 2, N) if (j - i) % N not in (1, N - 1)]))
elif mode == 'singlesTT':
    # all T blocks singletons, but a T-T chord
    for i in range(N):
        sol.add(z3.Or(M.s[i], M.s[(i + 1) % N]))
    sol.add(z3.Or([z3.And(z3.Not(M.s[i]), z3.Not(M.s[j]), M.adj(i, j)) for i in range(N) for j in range(i + 2, N) if (j - i) % N not in (1, N - 1)]))
M.runs_and_nontrivial(); M.joins(fam='J')
t0 = time.time(); r = sol.check()
print('N', N, 'dmin', dmin, 'smin', smin, 'R', R, mode, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb)
