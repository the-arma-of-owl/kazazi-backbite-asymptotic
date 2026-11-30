"""SAT check of the Shortest Block Theorem with exactly the joins of the proof:
N, m; W = [1..m] (A->B), x = 0 in A, y = m+1 in B; |S| >= ceil((N+1)/2); every transition block has length >= m
(NOLESS = m) and there are >= mint transitions; d(v) >= ceil((N+1)/2) for v in W only (no other degree bounds);
S-S chords allowed (irrelevant); forbidden: (Ba), (Bc), Lemma J (x,y), and the 2-piece MJ splits M_j.
Expect UNSAT.  Usage: verify_sbt.py N m mint"""
import sys, z3, time
N = int(sys.argv[1]); m = int(sys.argv[2]); mint = int(sys.argv[3]); h = (N + 2) // 2
E = {}
s = [z3.Bool('s%d' % i) for i in range(N)]; A = [z3.Bool('A%d' % i) for i in range(N)]
def adj(p, q):
    p %= N; q %= N
    if p == q: return z3.BoolVal(False)
    if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
    a_, b_ = min(p, q), max(p, q)
    if (a_, b_) not in E: E[(a_, b_)] = z3.Bool('e%d_%d' % (a_, b_))
    return E[(a_, b_)]
sol = z3.Solver()
for i in range(N):
    for j in range(i + 1, N): adj(i, j)
x, y = 0, m + 1; W = list(range(1, m + 1)); a, c = 1, m
sol.add(s[x], A[x], s[y], z3.Not(A[y]))
for v in W: sol.add(z3.Not(s[v]))
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
sol.add(z3.PbGe([(v, 1) for v in s], h))
# NOLESS = m: no transition block of length k < m
for k in range(1, m):
    for i in range(N):
        sol.add(z3.Not(z3.And([s[(i - 1) % N], s[(i + k) % N], A[(i - 1) % N] != A[(i + k) % N]] + [z3.Not(s[(i + j) % N]) for j in range(k)])))
# >= mint transitions: count transition-block left ends
Lc = [z3.Bool('Lc_%d' % i) for i in range(N)]; Rc = [z3.Bool('Rc_%d' % i) for i in range(N)]
for i in range(N):
    p_ = (i - 1) % N; q_ = (i + 1) % N
    sol.add(Lc[i] == z3.If(s[p_], A[p_], Lc[p_])); sol.add(Rc[i] == z3.If(s[q_], A[q_], Rc[q_]))
lend = [z3.And(z3.Not(s[i]), s[(i - 1) % N], Lc[i] != Rc[i]) for i in range(N)]
sol.add(z3.PbGe([(v, 1) for v in lend], mint))
for v in W: sol.add(z3.PbGe([(adj(v, j), 1) for j in range(N) if j != v], h))
for yp in range(N): sol.add(z3.Implies(z3.And(s[yp], z3.Not(A[yp])), z3.Not(adj(a, yp + 1))))   # (Ba)
for xp in range(N): sol.add(z3.Implies(z3.And(s[xp], A[xp]), z3.Not(adj(c, xp - 1))))           # (Bc)
U = list(range(y, N))                                   # u in [y, x-1]
for u in U: sol.add(z3.Not(z3.And(adj(c, u), adj(a, u + 1))))                                   # (J)
for j in range(1, m if "noMJ" not in sys.argv else 1):                                   # (M_j): [t_1..t_j][t_{j+1}..t_m]
    tj, tj1 = W[j - 1], W[j]
    for u1 in U:
        for u2 in U:
            if u1 != u2:
                sol.add(z3.Not(z3.And(adj(tj, u1), adj(a, u1 + 1), adj(c, u2), adj(tj1, u2 + 1))))
t0 = time.time(); r = sol.check()
print('SBT check N', N, 'm', m, 'mint', mint, r, '%.1fs' % (time.time() - t0), flush=True)
