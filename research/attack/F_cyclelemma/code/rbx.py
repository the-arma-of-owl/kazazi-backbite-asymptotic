"""Small Python toolkit for R_b(G) exploration (n <= 11).
Paths are tuples (w_1, ..., w_n) with w_n = b."""
import sys, itertools, collections
def parse_g6(s):
    s = s.strip(); n = ord(s[0]) - 63; adj = [set() for _ in range(n)]; bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for t in range(5, -1, -1): bits.append((v >> t) & 1)
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: adj[i].add(j); adj[j].add(i)
            k += 1
    return n, adj
def ham_paths_ending(adj, n, b):
    out = []
    def dfs(p, used):
        if len(p) == n:
            out.append(tuple(reversed(p))); return
        for w in adj[p[-1]]:
            if not (used >> w) & 1:
                p.append(w); dfs(p, used | (1 << w)); p.pop()
    dfs([b], 1 << b); return out
def moves(P, adj):
    n = len(P); a = P[0]
    for k in range(2, n):  # 0-based index k, target P[k], k>=2 means position >=3
        if P[k] in adj[a]:
            yield P[k-1::-1] + P[k:], k
def bfs(adj, src, n, b, targets=None):
    dist = {src: 0}; par = {src: None}; dq = collections.deque([src])
    while dq:
        P = dq.popleft()
        if targets is not None and P in targets: return dist, par, P
        for Q, k in moves(P, adj):
            if Q not in dist:
                dist[Q] = dist[P] + 1; par[Q] = P; dq.append(Q)
    return dist, par, None
def cyc_paths(C, adj, b, S):
    """F_x and B_x for x in S on cycle C (list)."""
    m = len(C); pos = {v: i for i, v in enumerate(C)}; F = {}; B = {}
    for x in S:
        i = pos[x]
        F[x] = tuple(C[(i+1+j) % m] for j in range(m)) + (b,)
        B[x] = tuple(C[(i-1-j) % m] for j in range(m)) + (b,)
    return F, B
def runs(C, S):
    m = len(C); inS = [v in S for v in C]
    if all(inS): return [list(C)]
    # rotate so that C[0] not in S
    i0 = inS.index(False); CC = C[i0:] + C[:i0]; out = []; cur = []
    for v in CC:
        if v in S: cur.append(v)
        else:
            if cur: out.append(cur); cur = []
    if cur: out.append(cur)
    return out
