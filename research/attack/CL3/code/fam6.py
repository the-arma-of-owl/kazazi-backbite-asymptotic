"""Which Lemma-J pair classes are needed?  >= mint transitions, transition ENDS d >= dmin, |S| >= smin.
fam: '+'-separated subset of {TT, TX, XT, XX, B}:  T = the end is a transition-block end, X = otherwise
     (first letter: a = x+1, second: c = y-1);  B = all B-joins.
Usage: fam5.py N dmin smin mint fam [nosingle]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); dmin = int(sys.argv[2]); smin = int(sys.argv[3]); mint = int(sys.argv[4]); fam = set(sys.argv[5].split('+'))
nosingle = len(sys.argv) > 6 and sys.argv[6] == 'nosingle'
who = sys.argv[7] if len(sys.argv) > 7 else 'both'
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
def WHO(i):
    return {'both': z3.Or(lend[i], rend[i]), 'left': lend[i], 'right': rend[i]}[who]
for i in range(N):
    if nosingle: sol.add(z3.Not(z3.And(lend[i], rend[i])))
    sol.add(z3.Implies(WHO(i), z3.PbGe(M.nbrs(i), dmin)))
for i in range(N):
    sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
sol.add(z3.Or([z3.And(s[i], A[i]) for i in range(N)])); sol.add(z3.Or([z3.And(s[i], z3.Not(A[i])) for i in range(N)]))
sol.add(s[0], A[0])
for x in range(N):
    for y in range(N):
        if x == y or y == (x + 1) % N: continue
        diff = z3.And(s[x], s[y], A[x] != A[y])
        ta = lend[(x + 1) % N]; tc = rend[(y - 1) % N]
        cls = {'TT': z3.And(ta, tc), 'TX': z3.And(ta, z3.Not(tc)), 'XT': z3.And(z3.Not(ta), tc), 'XX': z3.And(z3.Not(ta), z3.Not(tc))}
        allowed = z3.Or([cls[f] for f in fam if f in cls]) if any(f in cls for f in fam) else z3.BoolVal(False)
        u = y
        while u != x:
            up = (u + 1) % N
            isB = (u == y or up == x)
            act = z3.Or(allowed, z3.BoolVal(isB and 'B' in fam))
            sol.add(z3.Not(z3.And(diff, act, M.adj(y - 1, u), M.adj(x + 1, up))))
            u = up
t0 = time.time(); r = sol.check()
print('N', N, 'dmin', dmin, 'smin', smin, 'mint', mint, sorted(fam), 'nosingle' if nosingle else '', 'who=' + who, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(sol.model()); show(lab, nb)
