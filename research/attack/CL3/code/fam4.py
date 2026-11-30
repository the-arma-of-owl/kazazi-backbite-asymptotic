"""Which Lemma-J pairs are needed (>= mint transitions, degree bound only at transition ends)?
fam: 'TT'  : only pairs (x,y) with x+1 = left end of a transition block and y-1 = right end of a transition block
     'TT+B': TT plus all B-joins (u = y or u+1 = x) for arbitrary x,y
     'J'   : all Lemma J
Usage: fam4.py N dmin smin mint fam"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); dmin = int(sys.argv[2]); smin = int(sys.argv[3]); mint = int(sys.argv[4]); fam = sys.argv[5]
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
for i in range(N):
    sol.add(z3.Implies(z3.Or(lend[i], rend[i]), z3.PbGe(M.nbrs(i), dmin)))
for i in range(N):
    sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
sol.add(z3.Or([z3.And(s[i], A[i]) for i in range(N)])); sol.add(z3.Or([z3.And(s[i], z3.Not(A[i])) for i in range(N)]))
sol.add(s[0], A[0])
for x in range(N):
    for y in range(N):
        if x == y or y == (x + 1) % N: continue
        diff = z3.And(s[x], s[y], A[x] != A[y])
        tt = z3.And(lend[(x + 1) % N], rend[(y - 1) % N])
        u = y
        while u != x:
            up = (u + 1) % N
            isB = (u == y or up == x)
            if fam == 'J':
                c = diff
            elif fam == 'TT':
                c = z3.And(diff, tt)
            elif fam == 'TT+B':
                c = diff if isB else z3.And(diff, tt)
            sol.add(z3.Not(z3.And(c, M.adj(y - 1, u), M.adj(x + 1, up))))
            u = up
t0 = time.time(); r = sol.check()
print('N', N, 'dmin', dmin, 'smin', smin, 'mint', mint, fam, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb)
