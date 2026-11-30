"""SAT search (z3) for a counterexample to H_J-connectivity.
Cycle 0..N-1 (N = n-1), chords e[i][j], S membership s[i], class A[i] on S.
Hypothesis modes:
  'dirac' : n = N+1, every vertex of G has degree >= ceil(n/2):  T: deg' >= ceil(n/2), S: deg' >= ceil(n/2)-1, |S| >= ceil(n/2)
  'T'     : only T: deg' >= ceil(n/2)    (CL_T hypothesis)
  'dirac+c': all degrees >= ceil(n/2)+c
Constraints: no H_J edge between A and B (E0 and Lemma J), both classes nonempty.
Usage: python3 hjsat.py N mode [c] [timeout_s]"""
import sys, z3, itertools, time
N = int(sys.argv[1]); mode = sys.argv[2]; c = int(sys.argv[3]) if len(sys.argv) > 3 else 0
tmo = int(sys.argv[4]) if len(sys.argv) > 4 else 3600
bonly = len(sys.argv) > 5 and sys.argv[5] == 'B'
fam = sys.argv[5] if len(sys.argv) > 5 else 'all'
wmax = int(sys.argv[6]) if len(sys.argv) > 6 else 10**9
n = N + 1; half = (n + 1) // 2
E = {}
def adj(p, q):
    p %= N; q %= N
    if p == q: return z3.BoolVal(False)
    if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
    a, b = min(p, q), max(p, q)
    if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
    return E[(a, b)]
s = [z3.Bool('s_%d' % i) for i in range(N)]
A = [z3.Bool('A_%d' % i) for i in range(N)]
sol = z3.Solver(); sol.set('timeout', tmo * 1000)
for i in range(N):
    for j in range(i + 1, N): adj(i, j)
def deg(i):
    return [adj(i, j) for j in range(N) if j != i]
for i in range(N):
    d = deg(i)
    if mode in ('dirac', 'dTm', 'dSm', 'dBm'):
        need_T = half + c - (1 if mode == 'dTm' else 0); need_S = half + c - 1 - (1 if mode == 'dSm' else 0)
        sol.add(z3.If(s[i], z3.PbGe([(x, 1) for x in d], need_S), z3.PbGe([(x, 1) for x in d], need_T)))
    elif mode == 'Tk':
        import os
        kS = int(os.environ.get('KS', '0')); kB = int(os.environ.get('KB', '0'))
        sol.add(z3.If(s[i], z3.PbGe([(x, 1) for x in d], half - 1 - kS), z3.PbGe([(x, 1) for x in d], half)))
    elif mode == 'T':
        sol.add(z3.Or(s[i], z3.PbGe([(x, 1) for x in d], half + c)))
if mode in ('dirac', 'dTm', 'dSm', 'dBm'):
    sol.add(z3.PbGe([(x, 1) for x in s], half + c - (1 if mode == 'dBm' else 0)))
if mode == 'Tk':
    import os
    kB = int(os.environ.get('KB', '0'))
    sol.add(z3.PbGe([(x, 1) for x in s], half - kB))
# F1: consecutive S vertices same class
for i in range(N):
    sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
# F2: Lemma J joins
for x in range(N):
    for y in range(N):
        if x == y or y == (x + 1) % N: continue
        wlen = (y - x - 1) % N
        if wlen > wmax: continue
        diff = z3.And(s[x], s[y], A[x] != A[y])
        if fam == 'TT': diff = z3.And(diff, z3.Not(s[(x + 1) % N]), z3.Not(s[(y - 1) % N]))
        if fam == 'Ta': diff = z3.And(diff, z3.Not(s[(x + 1) % N]))
        if fam == 'Tc': diff = z3.And(diff, z3.Not(s[(y - 1) % N]))
        if fam == 'Tor': diff = z3.And(diff, z3.Or(z3.Not(s[(x + 1) % N]), z3.Not(s[(y - 1) % N])))
        u = y
        while u != x:
            if (not bonly) or u == y or (u + 1) % N == x:
                sol.add(z3.Not(z3.And(diff, adj(y - 1, u), adj(x + 1, u + 1))))
            u = (u + 1) % N
# nontrivial
sol.add(z3.Or([z3.And(s[i], A[i]) for i in range(N)]))
sol.add(z3.Or([z3.And(s[i], z3.Not(A[i])) for i in range(N)]))
# symmetry breaking: vertex 0 in S and in A
sol.add(s[0], A[0])
t0 = time.time(); r = sol.check(); dt = time.time() - t0
print('N', N, 'n', n, 'mode', mode, 'c', c, 'result', r, 'time %.1f' % dt, flush=True)
if r == z3.sat:
    m = sol.model()
    S = [i for i in range(N) if z3.is_true(m.eval(s[i]))]
    cls = {i: (1 if z3.is_true(m.eval(A[i])) else 0) for i in S}
    edges = [(i, (i + 1) % N) for i in range(N)] + [k for k, v in E.items() if z3.is_true(m.eval(v))]
    print('S', S, 'classes', cls)
    print('edges', sorted(tuple(sorted(e)) for e in edges))
    # graph6 of G = G' + b (b = N)
    adjm = [[0] * n for _ in range(n)]
    for a, b2 in edges: adjm[a][b2] = adjm[b2][a] = 1
    for i in S: adjm[i][N] = adjm[N][i] = 1
    bits = []
    for j in range(1, n):
        for i in range(j): bits.append(adjm[i][j])
    while len(bits) % 6: bits.append(0)
    g6 = chr(n + 63) + ''.join(chr(63 + int(''.join(map(str, bits[k:k + 6])), 2)) for k in range(0, len(bits), 6))
    print('G6', g6, 'b', N, 'C', ','.join(map(str, range(N))))
    print('degrees', [sum(row) for row in adjm])
