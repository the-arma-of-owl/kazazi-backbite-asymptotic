"""LOCAL m-block lemma check (CEGAR): positions 0 = x (A), 1..m = W (T), m+1 = y (B); N odd (or any);
|S| >= smin; all vertices of W have d >= D (default (N+1)//2... use h = (N+2)//2);
forbidden joins: B-join at a = 1 (a ~ y'+1, y' in B), B-join at c = m (c ~ x'-1, x' in A),
Lemma J for (x, y), and MJ for (x, y) (lazily, all piece structures).  Other T-vertices: no degree condition.
Usage: localblock.py N m [smin] [D] [extra]   extra 'Wonly': degree bound only at the two ends"""
import sys, z3, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from mjlib import mj_cert
N = int(sys.argv[1]); m = int(sys.argv[2]); h = (N + 2) // 2
smin = int(sys.argv[3]) if len(sys.argv) > 3 else h
D = int(sys.argv[4]) if len(sys.argv) > 4 else h
extra = sys.argv[5] if len(sys.argv) > 5 else ''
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
for (p, q), v in E.items(): sol.add(z3.Implies(z3.And(s[p], s[q]), z3.Not(v)))
x, y = 0, m + 1; a, c = 1, m
sol.add(s[x], A[x], s[y], z3.Not(A[y]))
for i in range(1, m + 1): sol.add(z3.Not(s[i]))
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
sol.add(z3.PbGe([(v, 1) for v in s], smin))
Wset = [a, c] if extra == 'Wonly' else list(range(1, m + 1))
for t in Wset: sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], D))
for yp in range(N): sol.add(z3.Implies(z3.And(s[yp], z3.Not(A[yp])), z3.Not(adj(a, yp + 1))))
for xp in range(N): sol.add(z3.Implies(z3.And(s[xp], A[xp]), z3.Not(adj(c, xp - 1))))
for u in range(y, N): sol.add(z3.Not(z3.And(adj(c, u), adj(a, u + 1))))
import os
if os.environ.get('NOSINGLE'):
    Lc = [z3.Bool('Lc_%d' % i) for i in range(N)]; Rc = [z3.Bool('Rc_%d' % i) for i in range(N)]
    for i in range(N):
        p_ = (i - 1) % N; q_ = (i + 1) % N
        sol.add(Lc[i] == z3.If(s[p_], A[p_], Lc[p_])); sol.add(Rc[i] == z3.If(s[q_], A[q_], Rc[q_]))
    for i in range(N):
        sol.add(z3.Not(z3.And(z3.Not(s[i]), s[(i - 1) % N], s[(i + 1) % N], A[(i - 1) % N] != A[(i + 1) % N])))
    if os.environ.get('NOLESS'):
        Lmin = int(os.environ.get('NOLESS'))
        # no transition block of length k < Lmin: S at i-1, T at i..i+k-1, S at i+k, classes differ
        for k in range(1, Lmin):
            for i in range(N):
                sol.add(z3.Not(z3.And([s[(i - 1) % N], s[(i + k) % N], A[(i - 1) % N] != A[(i + k) % N]] + [z3.Not(s[(i + j) % N]) for j in range(k)])))
    if os.environ.get('NOSHORT'):
        # no transition block of length 2: T,T with S before and S after of different classes
        for i in range(N):
            sol.add(z3.Not(z3.And(s[(i - 1) % N], z3.Not(s[i]), z3.Not(s[(i + 1) % N]), s[(i + 2) % N], A[(i - 1) % N] != A[(i + 2) % N])))
STRUCT = {}
t0 = time.time(); it = 0
while True:
    r = sol.check(); it += 1
    if r != z3.sat:
        print('local %d-block N %d smin %d D %d %s: %s after %d iterations %.1fs' % (m, N, smin, D, extra, r, it, time.time() - t0), 'piece-size structures used:', STRUCT, flush=True); break
    mm = sol.model()
    Aj = [[(i != j and z3.is_true(mm.eval(adj(i, j)))) for j in range(N)] for i in range(N)]
    cert = mj_cert(N, lambda p, q: Aj[p % N][q % N], x, y)
    if cert is None:
        lab = ''.join(('A' if z3.is_true(mm.eval(A[i])) else 'B') if z3.is_true(mm.eval(s[i])) else 'T' for i in range(N))
        print('local %d-block N %d: SAT (no local join) after %d iterations' % (m, N, it), lab, flush=True)
        for t in range(1, m + 1): print('  T%d' % t, ''.join(lab[j] if Aj[t][j] else ('*' if j == t else '.') for j in range(N)), sum(Aj[t]))
        break
    STRUCT[tuple((q - p) % N + 1 for (p, q, u) in cert)] = STRUCT.get(tuple((q - p) % N + 1 for (p, q, u) in cert), 0) + 1
    sol.add(z3.Not(z3.And([adj(q, u) for (p, q, u) in cert] + [adj(p, u + 1) for (p, q, u) in cert])))
