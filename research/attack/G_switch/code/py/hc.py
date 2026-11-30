#!/usr/bin/env python3
"""Small helpers: Hamiltonian cycles, 3-switch graph, shortest paths (for n<=9)."""
import itertools, sys
from collections import deque

def parse_g6(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1): bits.append((v >> b) & 1)
    E = set(); t = 0
    for j in range(1, n):
        for i in range(j):
            if bits[t]: E.add(frozenset((i, j)))
            t += 1
    return n, E

def ham_cycles(n, E):
    adj = {v: set() for v in range(n)}
    for e in E:
        a, b = tuple(e); adj[a].add(b); adj[b].add(a)
    out = []
    def rec(path, vis):
        if len(path) == n:
            if 0 in adj[path[-1]] and path[1] < path[-1]:
                out.append(tuple(path))
            return
        for w in adj[path[-1]]:
            if w not in vis:
                vis.add(w); path.append(w); rec(path, vis); path.pop(); vis.discard(w)
    rec([0], {0})
    return out, adj

def edges_of_cycle(c):
    n = len(c)
    return frozenset(frozenset((c[i], c[(i+1) % n])) for i in range(n))

def edges_of_path(p):
    return frozenset(frozenset((p[i], p[i+1])) for i in range(len(p)-1))

def switch_graph(cycles, k):
    es = [edges_of_cycle(c) for c in cycles]
    N = len(es)
    nb = [[] for _ in range(N)]
    for i in range(N):
        for j in range(i+1, N):
            if len(es[i] ^ es[j]) <= 2*k:
                nb[i].append(j); nb[j].append(i)
    return es, nb

def bfs_path(nb, S, T):
    T = set(T); prev = {s: None for s in S}; dq = deque(S)
    while dq:
        x = dq.popleft()
        if x in T:
            path = [x]
            while prev[path[-1]] is not None: path.append(prev[path[-1]])
            return path[::-1]
        for y in nb[x]:
            if y not in prev:
                prev[y] = x; dq.append(y)
    return None

def K(Q, adj, es_index):
    n = len(Q); a, b = Q[0], Q[-1]
    PE = edges_of_path(Q)
    res = []
    if b in adj[a]:
        res.append(es_index[PE | {frozenset((a, b))}])
    for i in range(1, n-2):
        if Q[i+1] in adj[a] and Q[i] in adj[b]:
            C = (PE - {frozenset((Q[i], Q[i+1]))}) | {frozenset((a, Q[i+1])), frozenset((b, Q[i]))}
            res.append(es_index[C])
    return res
