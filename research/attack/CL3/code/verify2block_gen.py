"""Exhaustive-by-SAT check of the 2-block lemma: N odd, |S| >= (N+1)/2, positions 0 = x (A), 1 = a, 2 = c (T),
3 = y (B); d(a), d(c) >= (N+1)/2; only these joins are forbidden:
  (B1) a ~ y'+1 for y' in B (B-join at a);  (B2) c ~ x'-1 for x' in A (B-join at c);
  (J)  c ~ u and a ~ u+1 for u in [3, N-1]  (Lemma J for (x, y), u in [y, x-1]);
  (M)  a ~ u, u+1 and c ~ u', u'+1 for distinct u, u' in [3, N-1]  (MJ with two singleton pieces).
Classes of other S-vertices free (runs constant), no S-S chords.  Expect UNSAT.  Usage: verify2block.py N"""
import sys, z3, time
N = int(sys.argv[1]); h = (N + 2) // 2; hS = int(sys.argv[2]) if len(sys.argv) > 2 else h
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
sol.add(s[0], A[0], z3.Not(s[1]), z3.Not(s[2]), s[3], z3.Not(A[3]))
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
sol.add(z3.PbGe([(x, 1) for x in s], hS))
for t in (1, 2): sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], h))
a, c = 1, 2
for yp in range(N):   # B1
    sol.add(z3.Implies(z3.And(s[yp], z3.Not(A[yp])), z3.Not(adj(a, yp + 1))))
for xp in range(N):   # B2
    sol.add(z3.Implies(z3.And(s[xp], A[xp]), z3.Not(adj(c, xp - 1))))
U = list(range(3, N))  # u in [y, x-1] = [3, N-1]
for u in U: sol.add(z3.Not(z3.And(adj(c, u), adj(a, u + 1))))
Ea = {u: z3.And(adj(a, u), adj(a, u + 1)) for u in U}; Ec = {u: z3.And(adj(c, u), adj(c, u + 1)) for u in U}
for u in U:
    for v in U:
        if u != v: sol.add(z3.Not(z3.And(Ea[u], Ec[v])))
t0 = time.time(); r = sol.check(); print('2-block lemma check N', N, r, '%.1fs' % (time.time() - t0))
