"""Independent checker (fresh code, no imports from the project).  Input: adjacency file (n, then n rows of 0/1),
b = n-1, cycle C = 0..N-1 (N = n-1).  Checks: C is a cycle of G-b; prints degrees; computes the graph H on S with
x~y if consecutive on C or Lemma J applies to (x,y) [some u in [y,x-1] with y-1 ~ u and x+1 ~ u+1]; components."""
import sys
L = open(sys.argv[1]).read().split()
n = int(L[0]); M = L[1:1 + n]
adj = [[M[i][j] == '1' for j in range(n)] for i in range(n)]
N = n - 1; b = N
assert all(adj[i][j] == adj[j][i] for i in range(n) for j in range(n)), 'not symmetric'
assert all(not adj[i][i] for i in range(n))
for i in range(N): assert adj[i][(i + 1) % N], ('cycle edge missing', i)
S = [i for i in range(N) if adj[b][i]]; T = [i for i in range(N) if not adj[b][i]]
dG = [sum(adj[i]) for i in range(n)]
print('n', n, 'N', N, '|S| = d(b) =', len(S), ' min deg over T (in G):', min(dG[t] for t in T), ' min deg over S (in G):', min(dG[s] for s in S), ' delta(G) =', min(dG), ' n/2 =', n / 2)
inS = [adj[b][i] for i in range(N)]
par = {x: x for x in S}
def f(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
def uni(x, y): par[f(x)] = f(y)
for x in S:
    if inS[(x + 1) % N]: uni(x, (x + 1) % N)
cnt = 0
for x in S:
    for y in S:
        if x == y or y == (x + 1) % N: continue
        a = (x + 1) % N; c = (y - 1) % N
        u = y
        while u != x:
            if adj[c][u] and adj[a][(u + 1) % N]:
                uni(x, y); cnt += 1; break
            u = (u + 1) % N
comps = {}
for x in S: comps.setdefault(f(x), []).append(x)
print('Lemma-J pairs found:', cnt, ' H components:', len(comps))
for c in comps.values(): print('  ', sorted(c))
