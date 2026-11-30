"""Which families of Lemma-J constraints suffice?  Hypothesis (STAR)+K (default K=0), optional lowdeg.
Families of the crossing edge e=(u,u+1) of a join (x,y,u):
  Bj  : B-joins (u == y or u+1 == x)
  TTt : u,u+1 in T, inside a transition block
  TTn : u,u+1 in T, inside a non-transition block
  ST  : u in S, u+1 in T  (non-B-join)
  TS  : u in T, u+1 in S  (non-B-join)
  SS  : u,u+1 in S (non-B-join; should be redundant)
Usage: exp5_fam.py N fams(comma) [K] [opts]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); fams = set(sys.argv[2].split(',')); K = int(sys.argv[3]) if len(sys.argv) > 3 else 0
opts = sys.argv[4] if len(sys.argv) > 4 else ''
M = Model(N); s = M.s; A = M.A
M.star(K=K, lowdeg=('lowdeg' in opts))
M.runs_and_nontrivial()
nc = [z3.Bool('nc_%d' % i) for i in range(N)]
pc = [z3.Bool('pc_%d' % i) for i in range(N)]
for i in range(N):
    M.sol.add(nc[i] == z3.If(s[(i + 1) % N], A[(i + 1) % N], nc[(i + 1) % N]))
    M.sol.add(pc[i] == z3.If(s[(i - 1) % N], A[(i - 1) % N], pc[(i - 1) % N]))
def famcond(x, y, u):
    up = (u + 1) % N
    if u == y or up == x:
        return z3.BoolVal('Bj' in fams)
    opts_ = []
    if 'TTt' in fams: opts_.append(z3.And(z3.Not(s[u]), z3.Not(s[up]), pc[u] != nc[u]))
    if 'TTn' in fams: opts_.append(z3.And(z3.Not(s[u]), z3.Not(s[up]), pc[u] == nc[u]))
    if 'ST' in fams: opts_.append(z3.And(s[u], z3.Not(s[up])))
    if 'TS' in fams: opts_.append(z3.And(z3.Not(s[u]), s[up]))
    if 'STt' in fams: opts_.append(z3.And(s[u], z3.Not(s[up]), pc[up] != nc[up]))
    if 'STn' in fams: opts_.append(z3.And(s[u], z3.Not(s[up]), pc[up] == nc[up]))
    if 'TSt' in fams: opts_.append(z3.And(z3.Not(s[u]), s[up], pc[u] != nc[u]))
    if 'TSn' in fams: opts_.append(z3.And(z3.Not(s[u]), s[up], pc[u] == nc[u]))
    if 'SS' in fams: opts_.append(z3.And(s[u], s[up]))
    return z3.Or(opts_) if opts_ else z3.BoolVal(False)
for x in range(N):
    for y in range(N):
        if x == y or y == (x + 1) % N: continue
        diff = z3.And(s[x], s[y], A[x] != A[y]); u = y
        while u != x:
            up = (u + 1) % N
            fc = famcond(x, y, u)
            if not z3.is_false(z3.simplify(fc)):
                M.sol.add(z3.Not(z3.And(diff, M.adj(y - 1, u), M.adj(x + 1, up), fc)))
            u = up
t0 = time.time(); r = M.sol.check()
print('N', N, 'fams', sorted(fams), 'K', K, opts, r, 'time %.1f' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(M.sol.model()); show(lab, nb)
