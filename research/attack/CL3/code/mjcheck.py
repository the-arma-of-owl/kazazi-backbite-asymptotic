"""Given a configuration (adjacency file, b = n-1, C = 0..N-1), compute components of H under Lemma J plus
the multi-piece joins MJ (pieces W_1..W_k, distinct insertion edges, q_i ~ u_i, p_i ~ u_i+1), k <= kmax.
Existence of an MJ certificate for (x, y) is decided by DP over the pieces with bipartite matching: for each
split of W into pieces we need a system of distinct representatives (edges) -> use max bipartite matching.
To keep it finite we enumerate splits by DFS with pruning (pieces whose endpoints have no common admissible edge
are skipped).  Usage: mjcheck.py adjfile kmax"""
import sys, itertools
L = open(sys.argv[1]).read().split(); n = int(L[0]); M = L[1:1 + n]; kmax = int(sys.argv[2])
adj = [[M[i][j] == '1' for j in range(n)] for i in range(n)]
N = n - 1; b = N
inS = [adj[b][i] for i in range(N)]
S = [i for i in range(N) if inS[i]]
def edges_for_piece(p, q, Pedges):
    return [u for u in Pedges if adj[q][u] and adj[p][(u + 1) % N]]
def has_sdr(lists):
    # bipartite matching pieces -> edges
    match = {}
    def try_(i, seen):
        for e in lists[i]:
            if e in seen: continue
            seen.add(e)
            if e not in match or try_(match[e], seen):
                match[e] = i; return True
        return False
    return all(try_(i, set()) for i in range(len(lists)))
def mj(x, y):
    m = (y - x - 1) % N
    W = [(x + 1 + i) % N for i in range(m)]
    Pedges = [(y + i) % N for i in range(N - m - 1)]     # u in [y, x-1]
    # DFS over cut positions
    best = [None]
    def dfs(start, lists, pieces):
        if start == m:
            if has_sdr(lists): best[0] = list(pieces); return True
            return False
        if len(pieces) >= kmax: return False
        for end in range(start, m):
            p, q = W[start], W[end]
            el = edges_for_piece(p, q, Pedges)
            if not el: continue
            lists.append(el); pieces.append((p, q))
            if has_sdr(lists) and dfs(end + 1, lists, pieces): return True
            lists.pop(); pieces.pop()
        return False
    dfs(0, [], [])
    return best[0]
par = {x: x for x in S}
def f(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
for x in S:
    if inS[(x + 1) % N]: par[f(x)] = f((x + 1) % N)
found = 0
for x in S:
    for y in S:
        if x == y or y == (x + 1) % N or f(x) == f(y): continue
        cert = mj(x, y)
        if cert is not None:
            par[f(x)] = f(y); found += 1
            print('join x=%d y=%d pieces=%s' % (x, y, cert))
comps = {}
for x in S: comps.setdefault(f(x), []).append(x)
print('kmax', kmax, 'components:', len(comps), [sorted(c) for c in comps.values()])
