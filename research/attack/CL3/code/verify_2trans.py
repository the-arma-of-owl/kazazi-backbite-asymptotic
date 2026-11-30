"""SAT check of the two-transition lemma with exactly its hypotheses: exactly 2 transitions; the B->A block
W' = [1..m] (0 in B, m+1 in A); d(v) >= (N+1)/2 for v in W' only; |S| >= (N+1)/2; all Lemma J constraints.
Expect UNSAT.  Usage: verify_2trans.py N m"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from model import Model
N = int(sys.argv[1]); m = int(sys.argv[2]); h = (N + 2) // 2
M = Model(N, ss_chords=True); sol = M.sol; s = M.s; A = M.A
sol.add(s[0], z3.Not(A[0]), s[m + 1], A[m + 1])
for i in range(1, m + 1): sol.add(z3.Not(s[i]))
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
sol.add(z3.PbGe([(v, 1) for v in s], h))
Lc = [z3.Bool('Lc_%d' % i) for i in range(N)]; Rc = [z3.Bool('Rc_%d' % i) for i in range(N)]
for i in range(N):
    p_ = (i - 1) % N; q_ = (i + 1) % N
    sol.add(Lc[i] == z3.If(s[p_], A[p_], Lc[p_])); sol.add(Rc[i] == z3.If(s[q_], A[q_], Rc[q_]))
lend = [z3.And(z3.Not(s[i]), s[(i - 1) % N], Lc[i] != Rc[i]) for i in range(N)]
sol.add(z3.PbEq([(v, 1) for v in lend], 2))
for v in range(1, m + 1): sol.add(z3.PbGe(M.nbrs(v), h))
sol.add(z3.Or([z3.And(s[i], A[i]) for i in range(N)])); sol.add(z3.Or([z3.And(s[i], z3.Not(A[i])) for i in range(N)]))
M.joins(fam='J')
t0 = time.time(); r = sol.check(); print('two-transition check N', N, 'm', m, r, '%.1fs' % (time.time() - t0), flush=True)
