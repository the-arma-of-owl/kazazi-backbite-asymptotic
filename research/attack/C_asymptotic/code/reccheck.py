#!/usr/bin/env python3
"""Check whether the two-branch recursion explains the goodness table:
   G(s,i) <== exists j in N_T(i):  G(s-e_i, j)  and  G(s-e_j, i)   (plus Gamma, AV checked elsewhere)
Classes are 0-based; T_k: path 0..k-1 plus edge {k-3,k-1} (k>=4); k=3 triangle.
Normalisation: if s[0]==0 and k>=4 -> drop class 0 (k-1 classes); for k==3 with a zero class -> K_{a,b}
(good iff a==b); a zero middle class -> not Hamiltonian (False)."""
import sys
table = {}
for line in open(sys.argv[1]):
    a, b = line.split('|'); s = tuple(map(int, a.split())); table[s] = b.strip()

def nbrs(k, i):
    if k == 3: return [j for j in range(3) if j != i]
    N = set()
    if i > 0: N.add(i - 1)
    if i < k - 1: N.add(i + 1)
    if i == k - 3: N.add(k - 1)
    if i == k - 1: N.add(k - 3)
    return sorted(N)

def G(s, i):
    """returns True/False/None (None = outside table)"""
    k = len(s)
    if s[i] <= 0: return False
    if sum(s) == 1: return True
    if k >= 4 and s[0] == 0:
        return G(s[1:], i - 1)
    if k >= 4 and any(x == 0 for x in s[1:]): return False
    if k == 3 and 0 in s:
        nz = [x for x in s if x > 0]
        if len(nz) == 1: return nz[0] == 1
        return nz[0] == nz[1]
    if k == 2:
        return s[0] == s[1]
    if s not in table: return None
    return table[s][i] == 'G'

def dec(s, i):
    t = list(s); t[i] -= 1; return tuple(t)

unexplained = []; explained = 0; total = 0; unknown = 0
for s, r in sorted(table.items(), key=lambda x: (sum(x[0]), x[0])):
    k = len(s)
    for i in range(k):
        if r[i] != 'G': continue
        total += 1
        ok = None
        for j in nbrs(k, i):
            a = G(dec(s, i), j); b = G(dec(s, j), i)
            if a is None or b is None:
                ok = ok if ok else None; continue
            if a and b: ok = True; break
            ok = False if ok is None else ok
        if ok: explained += 1
        elif ok is None: unknown += 1
        else: unexplained.append((s, i))
print(f"good (s,i) pairs: {total}; explained by the recursion: {explained}; children outside table: {unknown}; unexplained: {len(unexplained)}")
for x in unexplained[:40]: print("  unexplained:", x)
