"""SAT check of the 3-block lemma with exactly the joins used in the proof:
N odd, |S| >= (N+1)/2, no transition block of length 1 anywhere (NOSINGLE), W = {1,2,3} = (a,t,c), x = 0 (A),
y = 4 (B), d(a), d(t), d(c) >= (N+1)/2.  Forbidden joins: B-join at a, B-join at c, Lemma J (x,y),
MJ (x,y) with pieces {a}{t,c} (distinct edges) and {a,t}{c} (distinct edges).  Expect UNSAT.  Usage: N"""
import sys, z3, time
N = int(sys.argv[1]); h = (N + 1) // 2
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
a, t, c, x, y = 1, 2, 3, 0, 4
sol.add(s[x], A[x], z3.Not(s[a]), z3.Not(s[t]), z3.Not(s[c]), s[y], z3.Not(A[y]))
for i in range(N): sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
for i in range(N):   # NOSINGLE
    sol.add(z3.Not(z3.And(z3.Not(s[i]), s[(i - 1) % N], s[(i + 1) % N], A[(i - 1) % N] != A[(i + 1) % N])))
sol.add(z3.PbGe([(v, 1) for v in s], h))
for v in (a, t, c): sol.add(z3.PbGe([(adj(v, j), 1) for j in range(N) if j != v], h))
for yp in range(N): sol.add(z3.Implies(z3.And(s[yp], z3.Not(A[yp])), z3.Not(adj(a, yp + 1))))
for xp in range(N): sol.add(z3.Implies(z3.And(s[xp], A[xp]), z3.Not(adj(c, xp - 1))))
U = list(range(y, N))   # u in [y, x-1] = [4, N-1]
for u in U: sol.add(z3.Not(z3.And(adj(c, u), adj(a, u + 1))))
for u1 in U:
    for u2 in U:
        if u1 == u2: continue
        sol.add(z3.Not(z3.And(adj(a, u1), adj(a, u1 + 1), adj(c, u2), adj(t, u2 + 1))))   # {a}{t,c}
        sol.add(z3.Not(z3.And(adj(t, u1), adj(a, u1 + 1), adj(c, u2), adj(c, u2 + 1))))   # {a,t}{c}
t0 = time.time(); r = sol.check(); print('3-block lemma check N', N, r, '%.1fs' % (time.time() - t0), flush=True)
