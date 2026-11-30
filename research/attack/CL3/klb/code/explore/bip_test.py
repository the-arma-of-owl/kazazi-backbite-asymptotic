"""Near-bipartite test of RL / Claim E: K_{s,s} minus f-b plus f-r', b-l'."""
import sys, itertools
from gen2opt import rbwalk
from reduce2opt import resolve
s = int(sys.argv[1]) if len(sys.argv) > 1 else 6
n = 2*s
L = list(range(s)); R = list(range(s, 2*s))
adj = [set() for _ in range(n)]
def add(a, c): adj[a].add(c); adj[c].add(a)
for x in L:
    for y in R: add(x, y)
b = L[0]; f = R[0]; rp = R[1]; lp = L[1]
adj[f].discard(b); adj[b].discard(f)
add(f, rp); add(b, lp)
print('degrees', sorted(len(adj[v]) for v in range(n)))
w = L[2]
M = [R[2]]
Ls = [L[1]] + L[3:]; Rs = [R[1]] + R[3:]
# M alternates R L R ... R : m1 = R2, then L1, R1, L3, R3, ...
for a, c in zip(Ls, Rs): M += [a, c]
print('M', M, 'len', len(M))
Z = [f, w] + M + [b]; Zp = [f, w] + M[::-1] + [b]
assert len(set(Z)) == n
for a, c in zip(Z, Z[1:]): assert c in adj[a], (a, c)
for a, c in zip(Zp, Zp[1:]): assert c in adj[a], (a, c)
# relabel so that F = 0..p-1, M = p..p+k-1, b = n-1 for resolve()
order = Z; idx = {v: i for i, v in enumerate(order)}
adj2 = [set(idx[u] for u in adj[order[i]]) for i in range(n)]
p = 2; k = len(M)
print('resolve (base/extraction):', resolve(adj2, tuple(range(p)), tuple(range(p, p+k)), n-1))
print(rbwalk(adj, n, Z, Zp, 50000000))
