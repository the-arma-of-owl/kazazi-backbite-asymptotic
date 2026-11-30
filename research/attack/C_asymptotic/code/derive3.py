#!/usr/bin/env python3
"""D3(s,i): derivability of 'class i of J(s) is Posa-good' using
   base = exhaustive table (n <= NT, VERIFIED) and the recursion of Lemma DF with Reach certified by
   (RF) exists j in C: D3(s-e_j, i)   or  (ADV) i = k-3 (0-based), C ⊇ {k-2,k-1}, s strictly increasing
   up to index k-2   or (CNT) k==3 counting;   DF1: all j in C: D3(s-e_i, j).
   (Gamma and AV not checked here.)"""
import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(1000000)
table = {}
for line in open(sys.argv[1]):
    a, b = line.split('|'); table[tuple(map(int, a.split()))] = b.strip()
NT = max(sum(s) for s in table)

def nbrs(k, i):
    if k == 3: return [j for j in range(3) if j != i]
    N = set()
    if i > 0: N.add(i - 1)
    if i < k - 1: N.add(i + 1)
    if i == k - 3: N.add(k - 1)
    if i == k - 1: N.add(k - 3)
    return sorted(N)

def norm(s, i):
    while len(s) >= 4 and s[0] == 0:
        s = s[1:]; i -= 1
    return s, i

@lru_cache(maxsize=None)
def D(s, i):
    s, i = norm(s, i)
    k = len(s)
    if i < 0 or s[i] <= 0: return False
    if sum(s) == 1: return True
    if k >= 4 and any(x == 0 for x in s[1:]): return False
    if k == 3 and 0 in s:
        nz = [x for x in s if x > 0]
        return nz[0] == 1 if len(nz) == 1 else nz[0] == nz[1]
    if sum(s) <= NT:
        return s in table and table[s][i] == 'G'
    N = sum(s); nb = nbrs(k, i)
    for r in range(1, len(nb) + 1):
        for C in itertools.combinations(nb, r):
            if not all(D(tuple(x - (1 if l == i else 0) for l, x in enumerate(s)), j) for j in C): continue
            reach = any(D(tuple(x - (1 if l == j else 0) for l, x in enumerate(s)), i) for j in C)
            if not reach and k >= 4 and i == k - 3 and (k - 2 in C) and (k - 1 in C) and all(s[l] < s[l + 1] for l in range(k - 2)):
                reach = True
            if not reach and k == 3 and r == 1:
                j = C[0]
                if N >= 2 * s[i] and s[j] == max(s[l] for l in range(3) if l != i): reach = True
            if reach: return True
    return False

if __name__ == '__main__':
    for k in (4, 5, 6):
        print(f"k={k}:")
        for t in range(1, 8):
            for g in (1, 2, 3):
                s = tuple([t + g * l for l in range(k - 1)] + [t + g * (k - 2)])
                if sum(s) > 60: continue
                print(f"   gap {g} {str(s):30s} " + ''.join('D' if D(s, i) else '.' for i in range(k)), flush=True)
            s = tuple([t] * k)
            if sum(s) <= 60: print(f"   equal {str(s):30s} " + ''.join('D' if D(s, i) else '.' for i in range(k)), flush=True)
