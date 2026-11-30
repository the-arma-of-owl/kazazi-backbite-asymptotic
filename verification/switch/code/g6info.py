#!/usr/bin/env python3
import sys, itertools
def parse_g6(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1): bits.append((v >> b) & 1)
    E = set(); t = 0
    for j in range(1, n):
        for i in range(j):
            if bits[t]: E.add((i, j))
            t += 1
    return n, E
for s in sys.argv[1:]:
    n, E = parse_g6(s)
    adj = {v: sorted([u for u in range(n) if (min(u,v),max(u,v)) in E]) for v in range(n)}
    comp = sorted((i,j) for i in range(n) for j in range(i+1,n) if (i,j) not in E)
    degs = [len(adj[v]) for v in range(n)]
    print(s, "n=%d m=%d degs=%s" % (n, len(E), degs))
    print("  complement edges:", comp)
    for v in range(n): print("  ", v, adj[v])
