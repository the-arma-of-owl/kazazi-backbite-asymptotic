"""Fixed S/T/class pattern; find chord sets violating H_J (expect UNSAT); extract UNSAT core over
constraint groups: degree constraint per T-vertex ('deg_t'), Lemma-J constraints grouped by crossing edge u ('cross_u')."""
import sys, z3
pat = sys.argv[1]  # e.g. AAATTBBTTTAAATTBBTT  (A/B = S with class, T)
N = len(pat); n = N + 1; h = (n + 1) // 2
S = [c != 'T' for c in pat]; cls = {i: pat[i] for i in range(N) if S[i]}
print('N', N, 'h', h, '|S|', sum(S), 'T', N - sum(S))
E = {}
def adj(p, q):
    p %= N; q %= N
    if p == q: return z3.BoolVal(False)
    if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
    a, b = min(p, q), max(p, q)
    if S[a] and S[b]: return z3.BoolVal(False)   # WLOG no S-S chords
    if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
    return E[(a, b)]
sol = z3.Solver(); groups = {}
def grp(name):
    if name not in groups: groups[name] = z3.Bool('g_' + name)
    return groups[name]
for i in range(N):
    if not S[i]:
        d = [(adj(i, j), 1) for j in range(N) if j != i]
        sol.add(z3.Implies(grp('deg%d' % i), z3.PbGe(d, h)))
for x in range(N):
    for y in range(N):
        if x == y or not S[x] or not S[y] or cls[x] == cls[y] or y == (x + 1) % N: continue
        u = y
        while u != x:
            sol.add(z3.Implies(grp('cross%d' % u), z3.Not(z3.And(adj(y - 1, u), adj(x + 1, u + 1)))))
            u = (u + 1) % N
r = sol.check(list(groups.values())); print('result', r)
if r == z3.unsat:
    core = sol.unsat_core(); names = sorted(str(c)[2:] for c in core)
    # minimize core greedily
    cur = [groups[nm] for nm in names]
    changed = True
    while changed:
        changed = False
        for g in list(cur):
            trial = [c for c in cur if not c.eq(g)]
            if sol.check(trial) == z3.unsat:
                cur = trial; changed = True; break
    print('minimal core', sorted(str(c)[2:] for c in cur))
    print('pattern positions:', ' '.join('%d%s' % (i, pat[i]) for i in range(N)))
