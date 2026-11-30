"""Is there a labelled pattern in which EVERY transition block is locally satisfiable?
Local problem for block W (first vertex p): own chord copy E^p; degree (STAR) for the T-vertices of W only;
all Lemma-J constraints whose crossing edge is incident to W or to x_W (edges (x_W,t1),...,(tm,y_W)),
or ('allj') all Lemma-J constraints, evaluated in copy p.
Usage: exp6_local_all.py N [K] [opts]   opts: allj, trans4, lowdeg"""
import sys, z3, time
N = int(sys.argv[1]); K = int(sys.argv[2]) if len(sys.argv) > 2 else 0
opts = sys.argv[3] if len(sys.argv) > 3 else ''
s = [z3.Bool('s_%d' % i) for i in range(N)]; A = [z3.Bool('A_%d' % i) for i in range(N)]
sol = z3.Solver()
nc = [z3.Bool('nc_%d' % i) for i in range(N)]; pc = [z3.Bool('pc_%d' % i) for i in range(N)]
for i in range(N):
    sol.add(nc[i] == z3.If(s[(i + 1) % N], A[(i + 1) % N], nc[(i + 1) % N]))
    sol.add(pc[i] == z3.If(s[(i - 1) % N], A[(i - 1) % N], pc[(i - 1) % N]))
    sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
sol.add(z3.Or([z3.And(s[i], A[i]) for i in range(N)])); sol.add(z3.Or([z3.And(s[i], z3.Not(A[i])) for i in range(N)]))
sol.add(s[0], A[0])
# inblock[p][i]: vertex i is a T-vertex of the transition block whose first vertex is p
def arcT(p, i):
    # all of p..i are T
    L = []; k = p
    while True:
        L.append(z3.Not(s[k]))
        if k == i: break
        k = (k + 1) % N
    return z3.And(L)
start = [z3.And(s[(p - 1) % N], z3.Not(s[p]), pc[p] != nc[p]) for p in range(N)]
if 'trans4' in opts:
    sol.add(z3.PbGe([(st, 1) for st in start], 4))
sizeS = [(x, 1) for x in s]
for p in range(N):
    E = {}
    def adj(a, b):
        a %= N; b %= N
        if a == b: return z3.BoolVal(False)
        if (a - b) % N in (1, N - 1): return z3.BoolVal(True)
        lo, hi = min(a, b), max(a, b)
        if (lo, hi) not in E: E[(lo, hi)] = z3.Bool('e%d_%d_%d' % (p, lo, hi))
        return E[(lo, hi)]
    for i in range(N):
        for j in range(i + 1, N): adj(i, j)
    for (lo, hi), v in E.items(): sol.add(z3.Implies(z3.And(s[lo], s[hi]), z3.Not(v)))
    inb = [z3.And(start[p], arcT(p, i)) if True else None for i in range(N)]
    # degree for vertices of the block
    for i in range(N):
        terms = [(adj(i, j), 1) for j in range(N) if j != i] + [(s[j], 1) for j in range(N) if j != i]
        sol.add(z3.Implies(inb[i], z3.PbGe(terms, N + 1 + K)))
        if 'lowdeg' in opts:
            sol.add(z3.Implies(inb[i], z3.PbLe([(adj(i, j), 1) for j in range(N) if j != i], N // 2)))
    # crossing edges relevant: u = p-1 (x_W), or u in block (u in T and inb[u])
    for x in range(N):
        for y in range(N):
            if x == y or y == (x + 1) % N: continue
            diff = z3.And(s[x], s[y], A[x] != A[y]); u = y
            while u != x:
                up = (u + 1) % N
                if 'allj' in opts:
                    rel = start[p]
                else:
                    rel = z3.And(start[p], z3.Or(u == (p - 1) % N, inb[u]))
                    if u != (p - 1) % N:
                        rel = z3.And(start[p], inb[u])
                sol.add(z3.Implies(rel, z3.Not(z3.And(diff, adj(y - 1, u), adj(x + 1, up)))))
                u = up
t0 = time.time(); r = sol.check()
print('N', N, 'K', K, opts, r, '%.1fs' % (time.time() - t0), flush=True)
if r == z3.sat:
    m = sol.model()
    lab = ''.join(('A' if z3.is_true(m.eval(A[i])) else 'B') if z3.is_true(m.eval(s[i])) else 'T' for i in range(N))
    print('pattern', lab)
