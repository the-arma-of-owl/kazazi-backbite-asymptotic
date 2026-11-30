"""Fixed labelled pattern (A/B/T string).  Chords free (no S-S chords).  Constraint groups:
  deg<t>      : (STAR) degree condition for T-vertex t  (d(t) >= tau+1+K)
  e<u>        : all Lemma-J constraints whose crossing edge is (u,u+1)
  or finer with 'fine': j<x>_<y>_<u> per triple.
Find a minimal unsat core (greedy deletion).  Usage: core1.py PATTERN [K] [fine]"""
import sys, z3, time
pat = sys.argv[1]; K = int(sys.argv[2]) if len(sys.argv) > 2 else 0
fine = len(sys.argv) > 3 and sys.argv[3] == 'fine'
N = len(pat); S = [c != 'T' for c in pat]; tau = N - sum(S)
E = {}
def adj(p, q):
    p %= N; q %= N
    if p == q: return z3.BoolVal(False)
    if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
    a, b = min(p, q), max(p, q)
    if S[a] and S[b]: return z3.BoolVal(False)
    if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
    return E[(a, b)]
sol = z3.Solver(); groups = {}
def grp(name):
    if name not in groups: groups[name] = z3.Bool('g_' + name)
    return groups[name]
for i in range(N):
    if not S[i]:
        sol.add(z3.Implies(grp('deg%d' % i), z3.PbGe([(adj(i, j), 1) for j in range(N) if j != i], tau + 1 + K)))
for x in range(N):
    for y in range(N):
        if x == y or not S[x] or not S[y] or pat[x] == pat[y] or y == (x + 1) % N: continue
        u = y
        while u != x:
            up = (u + 1) % N
            g = grp('j%d_%d_%d' % (x, y, u)) if fine else grp('e%d' % u)
            sol.add(z3.Implies(g, z3.Not(z3.And(adj(y - 1, u), adj(x + 1, up)))))
            u = up
t0 = time.time()
r = sol.check(list(groups.values())); print('pattern', pat, 'N', N, 'tau', tau, 'K', K, 'result', r, '%.1fs' % (time.time() - t0))
if r == z3.unsat:
    cur = list(sol.unsat_core())
    # greedy minimisation
    i = 0
    while i < len(cur):
        trial = cur[:i] + cur[i + 1:]
        if sol.check(trial) == z3.unsat:
            cur = list(sol.unsat_core()) if len(sol.unsat_core()) < len(trial) else trial
            # restart index at 0 after shrink
            i = 0
        else:
            i += 1
    names = sorted(str(c)[2:] for c in cur)
    print('minimal core (%d):' % len(names), ' '.join(names))
    print('positions:', ' '.join('%d%s' % (i, pat[i]) for i in range(N)))
elif r == z3.sat:
    m = sol.model()
    for i in range(N):
        if not S[i]:
            nb = [j for j in range(N) if j != i and z3.is_true(m.eval(adj(i, j)))]
            print('  T', i, 'd', len(nb), ''.join(pat[j] if j in nb else '.' for j in range(N)))
