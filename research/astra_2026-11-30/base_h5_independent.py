# Independent check of the base h=5 of Astra's Theorem 1: R_b(K_{5,5} - M) connected for every matching M, anchor b.
from collections import deque
import itertools
def ham_paths_ending(adj, b, n):
    out = []
    def dfs(P, used):
        if len(P) == n: out.append(tuple(reversed(P))); return
        for v in adj[P[-1]]:
            if v not in used:
                used.add(v); P.append(v); dfs(P, used); P.pop(); used.discard(v)
    dfs([b], {b}); return out
def comp(start, adj):
    seen = {start}; q = deque([start])
    while q:
        P = q.popleft(); f = P[0]
        for i in range(2, len(P)):
            if P[i] in adj[f]:
                Q = P[i-1::-1] + P[i:]
                if Q not in seen: seen.add(Q); q.append(Q)
    return seen
h = 5; n = 2*h; U = list(range(h)); V = list(range(h, n))
for s in range(h+1):
    M = {(i, h+i) for i in range(s)}
    adj = {v: set() for v in range(n)}
    for u in U:
        for v in V:
            if (u, v) not in M: adj[u].add(v); adj[v].add(u)
    for b in (h, n-1):   # h: incident to the matching if s>0; n-1: nonincident if s<h
        inc = any(b == e[1] for e in M)
        allp = ham_paths_ending(adj, b, n)
        c = comp(allp[0], adj)
        print('s', s, 'anchor', b, 'incident' if inc else 'nonincident', 'paths', len(allp), 'component', len(c), 'OK' if len(c) == len(allp) else 'DISCONNECTED')
