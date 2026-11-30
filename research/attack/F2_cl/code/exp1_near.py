"""Near-counterexamples: (STAR) for all T-vertices except at most D of them, which may have d = tau (deficit 1)
(or deficit up to 'defmax').  Enumerate several solutions (blocking the labelled pattern).
Usage: exp1_near.py N D [maxsol] [opts]   opts: lowdeg, nonind (require a T-T chord or a T-block of length>=2),
       trans (deficient vertices must lie in transition blocks -- just reported)"""
import sys, z3, time, re
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); D = int(sys.argv[2]); maxsol = int(sys.argv[3]) if len(sys.argv) > 3 else 5
opts = sys.argv[4] if len(sys.argv) > 4 else ''
M = Model(N)
dv = [z3.Bool('def_%d' % i) for i in range(N)]
for i in range(N):
    terms = M.nbrs(i) + [(M.s[j], 1) for j in range(N) if j != i] + [(dv[i], 1)]
    M.sol.add(z3.Or(M.s[i], z3.PbGe(terms, N + 1)))
    if 'lowdeg' in opts:
        M.sol.add(z3.Or(M.s[i], z3.PbLe(M.nbrs(i), N // 2)))
    M.sol.add(z3.Implies(M.s[i], z3.Not(dv[i])))
M.sol.add(z3.PbLe([(d, 1) for d in dv], D))
if 'nonind' in opts:
    tt = []
    for (a, b), v in M.E.items():
        tt.append(z3.And(z3.Not(M.s[a]), z3.Not(M.s[b]), v))
    for i in range(N):
        tt.append(z3.And(z3.Not(M.s[i]), z3.Not(M.s[(i + 1) % N])))
    M.sol.add(z3.Or(tt))
M.runs_and_nontrivial()
nc = [z3.Bool('nc_%d' % i) for i in range(N)]
for i in range(N):
    M.sol.add(nc[i] == z3.If(M.s[(i + 1) % N], M.A[(i + 1) % N], nc[(i + 1) % N]))
pc = [z3.Bool('pc_%d' % i) for i in range(N)]
for i in range(N):
    M.sol.add(pc[i] == z3.If(M.s[(i - 1) % N], M.A[(i - 1) % N], pc[(i - 1) % N]))
trans = [z3.And(M.s[i], M.A[i] != nc[i]) for i in range(N)]
mt = re.search(r'trans(\d+)', opts)
if mt:
    M.sol.add(z3.PbGe([(t, 1) for t in trans], int(mt.group(1))))
if 'deftrans' in opts:
    # deficient vertices only inside transition blocks: T-vertex i in a transition block iff pc[i] != nc[i]
    for i in range(N):
        M.sol.add(z3.Implies(dv[i], pc[i] != nc[i]))
M.joins('J')
cnt = 0
t0 = time.time()
while cnt < maxsol:
    r = M.sol.check()
    print('N', N, 'D', D, opts, 'check', r, 'time %.1f' % (time.time() - t0), flush=True)
    if r != z3.sat:
        break
    m = M.sol.model()
    lab, nb = M.decode(m)
    defs = [i for i in range(N) if z3.is_true(m.eval(dv[i]))]
    show(lab, nb)
    print('  deficient (allowed):', defs, flush=True)
    cnt += 1
    # block this labelled pattern (S and classes)
    M.sol.add(z3.Or([M.s[i] != (lab[i] != 'T') for i in range(N)] +
                    [z3.And(M.s[i], M.A[i] != (lab[i] == 'A')) for i in range(N) if lab[i] != 'T']))
