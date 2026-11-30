#!/usr/bin/env python3
"""Fixed point of the DF recursion with three ways to certify Reach(front in Pi):
   (RF)  exists j in C with D(s-e_j, i)                    [Lemma RF: Posa-good in J-w  => reach front w]
   (ADV) J(s) strictly increasing up to class k-2 (0-based: s_0<...<s_{k-2}) and C contains both top
         classes k-2,k-1 (0-based) -- only possible when i = k-3 (0-based)       [Advancing]
   (CNT) k==3 (complete tripartite): N >= 2 s_i and C={j} with s_j = max_{l != i} s_l   [counting]
 DF1: for all j in C: D(s-e_i, j).   Gamma/AV are NOT checked here (assumed).
Base: |s|==1; complete bipartite K_{a,a} (proved).  C ranges over nonempty subsets of N(i)."""
import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(1000000)

def nbrs(k, i):
    if k == 3: return [j for j in range(3) if j != i]
    N = set()
    if i > 0: N.add(i - 1)
    if i < k - 1: N.add(i + 1)
    if i == k - 3: N.add(k - 1)
    if i == k - 1: N.add(k - 3)
    return sorted(N)

def norm(s, i):
    k = len(s)
    if k >= 4 and s[0] == 0: return norm(s[1:], i - 1)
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
        if len(nz) == 1: return nz[0] == 1
        return nz[0] == nz[1]
    N = sum(s)
    nb = nbrs(k, i)
    for r in range(1, len(nb) + 1):
        for C in itertools.combinations(nb, r):
            # DF1
            ok1 = True
            for j in C:
                t = list(s); t[i] -= 1
                if not D(tuple(t), j): ok1 = False; break
            if not ok1: continue
            # Reach
            reach = False
            for j in C:
                t = list(s); t[j] -= 1
                if D(tuple(t), i): reach = True; break
            if not reach and k >= 4 and i == k - 3 and (k - 2 in C) and (k - 1 in C):
                if all(s[l] < s[l + 1] for l in range(k - 2)): reach = True
            if not reach and k == 3 and len(C) == 1:
                j = C[0]
                if N >= 2 * s[i] and s[j] == max(s[l] for l in range(3) if l != i): reach = True
            if reach: return True
    return False

if __name__ == '__main__':
    table = {}
    if len(sys.argv) > 1:
        for line in open(sys.argv[1]):
            a, b = line.split('|'); table[tuple(map(int, a.split()))] = b.strip()
    bad = 0; good_in_table = 0; derived = 0
    for s, r in table.items():
        for i in range(len(s)):
            if r[i] == 'G': good_in_table += 1
            if D(s, i):
                derived += 1
                if r[i] != 'G': bad += 1; print("INCONSISTENT", s, i, r)
    print(f"table: good={good_in_table}, derivable={derived}, inconsistencies={bad}")
    for k in (3, 4, 5, 6):
        print(f"k={k}:")
        for t in range(1, 7):
            eq = tuple([t] * k)
            inc = tuple([t + l for l in range(k - 1)] + [t + k - 2])
            inc2 = tuple([t + 2 * l for l in range(k - 1)] + [t + 2 * (k - 2)])
            for name, s in (('equal', eq), ('incr', inc), ('incr2', inc2)):
                print(f"   {name:6s} {str(s):28s} " + ''.join('D' if D(s, i) else '.' for i in range(k)), flush=True)
