#!/usr/bin/env python3
"""Independent brute-force check of k-switch components of H_G.
Reads graph6 lines on stdin; for each graph prints
   <g6> N=<#cycles> c2=<..> c3=<..> c4=<..>
Cycles enumerated via itertools.permutations (vertex 0 first, reflection
removed); adjacency = |E(H) symdiff E(H')| <= 2k, computed pairwise."""
import sys, itertools

def parse_g6(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    E = set(); t = 0
    for j in range(1, n):
        for i in range(j):
            if bits[t]:
                E.add((i, j))
            t += 1
    return n, E

def cycles(n, E):
    adj = [[False]*n for _ in range(n)]
    for (i, j) in E:
        adj[i][j] = adj[j][i] = True
    out = []
    for perm in itertools.permutations(range(1, n)):
        if perm[0] > perm[-1]:
            continue
        seq = (0,) + perm
        ok = all(adj[seq[i]][seq[(i+1) % n]] for i in range(n))
        if ok:
            out.append(frozenset(tuple(sorted((seq[i], seq[(i+1) % n]))) for i in range(n)))
    return out

def comps(cyc, thr):
    N = len(cyc)
    par = list(range(N))
    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for a in range(N):
        for b in range(a+1, N):
            if len(cyc[a] ^ cyc[b]) <= thr:
                ra, rb = f(a), f(b)
                if ra != rb:
                    par[ra] = rb
    return len({f(x) for x in range(N)})

for line in sys.stdin:
    line = line.strip()
    if not line or line.startswith('>'):
        continue
    n, E = parse_g6(line)
    cyc = cycles(n, E)
    if not cyc:
        print(line, "N=0"); continue
    c2 = comps(cyc, 4); c3 = comps(cyc, 6); c4 = comps(cyc, 8)
    print(line, "N=%d c2=%d c3=%d c4=%d" % (len(cyc), c2, c3, c4))
