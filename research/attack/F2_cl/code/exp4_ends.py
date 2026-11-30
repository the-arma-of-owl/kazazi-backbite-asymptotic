"""(STAR) only for block-end T-vertices (t-1 in S or t+1 in S); interior T-vertices unconstrained.
Optionally only for ends of transition blocks ('transonly').  Usage: exp4_ends.py N K [opts]"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model, show
N = int(sys.argv[1]); K = int(sys.argv[2]); opts = sys.argv[3] if len(sys.argv) > 3 else ''
M = Model(N); s = M.s
nc = [z3.Bool('nc_%d' % i) for i in range(N)]
pc = [z3.Bool('pc_%d' % i) for i in range(N)]
for i in range(N):
    M.sol.add(nc[i] == z3.If(s[(i + 1) % N], M.A[(i + 1) % N], nc[(i + 1) % N]))
    M.sol.add(pc[i] == z3.If(s[(i - 1) % N], M.A[(i - 1) % N], pc[(i - 1) % N]))
for i in range(N):
    end = z3.Or(s[(i - 1) % N], s[(i + 1) % N])
    if 'transonly' in opts:
        end = z3.And(end, pc[i] != nc[i])
    if 'first' in opts:
        end = s[(i - 1) % N]
    terms = M.nbrs(i) + [(s[j], 1) for j in range(N) if j != i]
    M.sol.add(z3.Implies(z3.And(z3.Not(s[i]), end), z3.PbGe(terms, N + 1 + K)))
M.runs_and_nontrivial()
M.joins('J')
t0 = time.time(); r = M.sol.check()
print('N', N, 'K', K, opts, r, 'time %.1f' % (time.time() - t0), flush=True)
if r == z3.sat:
    lab, nb = M.decode(M.sol.model()); show(lab, nb)
