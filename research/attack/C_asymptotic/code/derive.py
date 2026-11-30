#!/usr/bin/env python3
"""Least fixed point of the two-branch recursion (ignoring Gamma/AV for now):
  D(s,i) = True if |s|==1, or s normalises to K_{a,a} (proved), or
           exists j in N(i): D(s-e_i, j) and D(s-e_j, i).
Reports which (s,i) are derivable, compared with the exhaustive table where available."""
import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(100000)

def nbrs(k, i):
    if k == 3: return [j for j in range(3) if j != i]
    N = set()
    if i > 0: N.add(i - 1)
    if i < k - 1: N.add(i + 1)
    if i == k - 3: N.add(k - 1)
    if i == k - 1: N.add(k - 3)
    return sorted(N)

@lru_cache(maxsize=None)
def D(s, i):
    k = len(s)
    if s[i] <= 0: return False
    if sum(s) == 1: return True
    if k >= 4 and s[0] == 0: return D(s[1:], i - 1)
    if k >= 4 and any(x == 0 for x in s[1:]): return False
    if k == 3 and 0 in s:
        nz = [x for x in s if x > 0]
        if len(nz) == 1: return nz[0] == 1
        return nz[0] == nz[1]          # K_{a,b}: Posa-good everywhere iff a == b (Lemma KAA; a!=b has no paths/bad)
    for j in nbrs(k, i):
        t1 = list(s); t1[i] -= 1; t2 = list(s); t2[j] -= 1
        if D(tuple(t1), j) and D(tuple(t2), i): return True
    return False

if __name__ == '__main__':
    table = {}
    if len(sys.argv) > 1:
        for line in open(sys.argv[1]):
            a, b = line.split('|'); table[tuple(map(int, a.split()))] = b.strip()
    # consistency: derivable must be good in table
    bad = 0
    for s, r in table.items():
        for i in range(len(s)):
            if D(s, i) and r[i] != 'G': bad += 1; print("INCONSISTENT", s, i, r)
    print("inconsistencies:", bad)
    # which balanced structures are derivable?
    for k in (3, 4, 5):
        print(f"k={k}:")
        for t in range(1, 9):
            for delta in range(0, 3):
                s = tuple(t + (delta if (k >= 4 and i < k - 2) else 0) * 0 for i in range(k))
            vecs = {}
            # equal classes t, and 'J-like' increasing s_i = t+i (top two equal)
            eq = tuple([t] * k)
            inc = tuple([t + i for i in range(k - 1)] + [t + k - 2])
            for name, s in (('equal', eq), ('increasing', inc)):
                print(f"   {name} {s}: " + ''.join('D' if D(s, i) else '.' for i in range(k)))
