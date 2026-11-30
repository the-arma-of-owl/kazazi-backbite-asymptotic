"""Bad configurations with >= TR transitions under the uniform weakened hypothesis d(t) >= tau + 1 + K (K<=0).
Usage: exp2_trans.py N K TR [maxsol] [opts]  opts: lowdeg, fam=B|J, edge=TT|T (crossing edge restriction)"""
import sys, z3, time, re
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); K = int(sys.argv[2]); TR = int(sys.argv[3])
maxsol = int(sys.argv[4]) if len(sys.argv) > 4 else 1
opts = sys.argv[5] if len(sys.argv) > 5 else ''
M = Model(N)
M.star(K=K, lowdeg=('lowdeg' in opts))
M.runs_and_nontrivial()
nc = [z3.Bool('nc_%d' % i) for i in range(N)]
for i in range(N):
    M.sol.add(nc[i] == z3.If(M.s[(i + 1) % N], M.A[(i + 1) % N], nc[(i + 1) % N]))
trans = [z3.And(M.s[i], M.A[i] != nc[i]) for i in range(N)]
M.sol.add(z3.PbGe([(t, 1) for t in trans], TR))
mt = re.search(r'exact(\d+)', opts)
if mt:
    M.sol.add(z3.PbLe([(t, 1) for t in trans], int(mt.group(1))))
if 'nonind' in opts:
    tt = []
    for (a, b), v in M.E.items():
        tt.append(z3.And(z3.Not(M.s[a]), z3.Not(M.s[b]), v))
    for i in range(N):
        tt.append(z3.And(z3.Not(M.s[i]), z3.Not(M.s[(i + 1) % N])))
    M.sol.add(z3.Or(tt))
if 'blk2' in opts:   # some T-block of length >= 2
    M.sol.add(z3.Or([z3.And(z3.Not(M.s[i]), z3.Not(M.s[(i + 1) % N])) for i in range(N)]))
fam = 'B' if 'fam=B' in opts else 'J'
edge_ok = None
if 'edge=TT' in opts:
    edge_ok = lambda u: z3.And(z3.Not(M.s[u]), z3.Not(M.s[(u + 1) % N]))
elif 'edge=T' in opts:
    edge_ok = lambda u: z3.Or(z3.Not(M.s[u]), z3.Not(M.s[(u + 1) % N]))
M.joins(fam, edge_ok=edge_ok)
t0 = time.time(); cnt = 0
while cnt < maxsol:
    r = M.sol.check()
    print('N', N, 'K', K, 'TR', TR, opts, r, 'time %.1f' % (time.time() - t0), flush=True)
    if r != z3.sat:
        break
    m = M.sol.model(); lab, nb = M.decode(m); show(lab, nb); cnt += 1
    M.sol.add(z3.Or([M.s[i] != (lab[i] != 'T') for i in range(N)] +
                    [z3.And(M.s[i], M.A[i] != (lab[i] == 'A')) for i in range(N) if lab[i] != 'T']))
