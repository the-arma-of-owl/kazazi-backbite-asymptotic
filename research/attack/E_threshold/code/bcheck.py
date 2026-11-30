#!/usr/bin/env python3
# bcheck.py: sanity checks of a bad set B_n: (1) dihedral closure, (2) closure under C-adding backbites
# (a C-adding move from a bad ordering must give a bad ordering), (3) no Hamiltonian path of C_n in B.
import sys
n = int(sys.argv[1]); B = [tuple(map(int, l.split())) for l in open(sys.argv[2]) if l.strip()]
def canon(p): return p if p[0] < p[-1] else tuple(reversed(p))
S = set(B); isC = lambda a, b: (a - b) % n in (1, n-1)
bad1 = bad2 = bad3 = 0
for p in B:
    for a in (1, -1):
        for b in (0, 1):
            q = canon(tuple((a*x + b) % n for x in p))
            if q not in S: bad1 += 1
    if all(isC(p[i], p[i+1]) for i in range(n-1)): bad3 += 1
    for k in range(2, n):
        if isC(p[0], p[k]) and canon(tuple(reversed(p[:k])) + p[k:]) not in S: bad2 += 1
    for k in range(0, n-2):
        if isC(p[-1], p[k]) and canon(p[:k+1] + tuple(reversed(p[k+1:]))) not in S: bad2 += 1
print(f"n={n} |B|={len(B)} dihedral-violations={bad1} C-move-closure-violations={bad2} C-paths-in-B={bad3}")
