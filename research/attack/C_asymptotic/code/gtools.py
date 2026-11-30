#!/usr/bin/env python3
"""Small graph constructions for attack C (graph6 output). Independent of other folders' code."""
import sys, itertools

def g6(n, edges):
    bits = []
    E = set((min(a, b), max(a, b)) for a, b in edges if a != b)
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if (i, j) in E else 0)
    while len(bits) % 6:
        bits.append(0)
    s = chr(n + 63)
    for k in range(0, len(bits), 6):
        v = 0
        for t in range(6):
            v = v * 2 + bits[k + t]
        s += chr(v + 63)
    return s

def blowup(sizes, Tedges):
    """blow-up of a graph on len(sizes) vertices (edge list Tedges on 0..k-1) with independent classes."""
    cls = []; c = 0
    for x in sizes:
        cls.append(list(range(c, c + x))); c += x
    E = [(a, b) for i, j in Tedges for a in cls[i] for b in cls[j]]
    return c, E, cls

def T_edges(k):
    # path 0..k-1 plus edge {k-3, k-1}
    return [(i, i + 1) for i in range(k - 1)] + [(k - 3, k - 1)]

def J(sizes):
    k = len(sizes)
    return blowup(sizes, T_edges(k))

def P2(n):
    return n, [(i, i + 1) for i in range(n - 1)] + [(i, i + 2) for i in range(n - 2)]

def circ(n, S):
    E = []
    for i in range(n):
        for s in S:
            E.append((i, (i + s) % n))
    return n, E

def add_vertex(n, E, nbrs):
    return n + 1, E + [(n, x) for x in nbrs]

if __name__ == '__main__':
    kind = sys.argv[1]
    if kind == 'J':
        s = list(map(int, sys.argv[2:]))
        n, E, cls = J(s); print(g6(n, E))
    elif kind == 'Jb':  # J(s) plus a vertex b joined to classes listed after '--'
        i = sys.argv.index('--')
        s = list(map(int, sys.argv[2:i])); cl = list(map(int, sys.argv[i + 1:]))
        n, E, cls = J(s)
        nb = [x for c in cl for x in cls[c]]
        n2, E2 = add_vertex(n, E, nb); print(g6(n2, E2))
    elif kind == 'P2':
        n, E = P2(int(sys.argv[2])); print(g6(n, E))
    elif kind == 'circ':
        n = int(sys.argv[2]); S = list(map(int, sys.argv[3:])); nn, E = circ(n, S); print(g6(nn, E))
    elif kind == 'Kmulti':
        s = list(map(int, sys.argv[2:])); k = len(s)
        n, E, cls = blowup(s, [(i, j) for i in range(k) for j in range(i + 1, k)]); print(g6(n, E))
    elif kind == 'blow':  # blow sizes... -- edges as i-j
        i = sys.argv.index('--')
        s = list(map(int, sys.argv[2:i])); T = [tuple(map(int, e.split('-'))) for e in sys.argv[i + 1:]]
        n, E, cls = blowup(s, T); print(g6(n, E))
