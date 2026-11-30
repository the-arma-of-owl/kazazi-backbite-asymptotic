#!/usr/bin/env python3
"""Check the universal-anchor lemma: if b is adjacent to all other vertices of H, then the number of components
of R_b(H) equals the number of components of R(H-b) (unanchored backbite graph, paths up to reversal)."""
import sys, random, subprocess
sys.path.insert(0, '.')
from gtools import g6

def ham_paths(n, adj):
    res = set()
    def rec(path, used):
        if len(path) == n:
            p = tuple(path); res.add(min(p, p[::-1])); return
        for w in adj[path[-1]]:
            if not used >> w & 1: rec(path + [w], used | 1 << w)
    for s in range(n): rec([s], 1 << s)
    return res

def R_components(n, adj):
    P = ham_paths(n, adj); idx = {p: i for i, p in enumerate(P)}; par = list(range(len(P)))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for p in P:
        for q in (p, p[::-1]):          # backbite at the end q[0]
            for k in range(2, n):
                if q[k] in adj[q[0]]:
                    r = tuple(reversed(q[:k])) + q[k:]
                    r = min(r, r[::-1]); a, b = find(idx[p]), find(idx[r])
                    if a != b: par[a] = b
    return len({find(i) for i in range(len(P))}), len(P)

rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
T = int(sys.argv[1]); mism = 0; tested = 0; items = []; meta = []
for t in range(T):
    m = rng.choice([4, 5, 6, 7, 8]); p = rng.choice([0.35, 0.5, 0.65, 0.8])
    adj = {i: set() for i in range(m)}
    for i in range(m):
        for j in range(i + 1, m):
            if rng.random() < p: adj[i].add(j); adj[j].add(i)
    comps, npaths = R_components(m, adj)
    E = [(i, j) for i in range(m) for j in adj[i] if i < j] + [(m, i) for i in range(m)]
    items.append(f"{g6(m + 1, E)} {m}\n"); meta.append((comps, npaths, m))
out = subprocess.run(['./rbc'], input=''.join(items), capture_output=True, text=True).stdout.strip().split('\n')
for line, (comps, npaths, m) in zip(out, meta):
    parts = line.split(); pb = int(parts[2].split('=')[1]); cb = int(parts[3].split('=')[1])
    tested += 1
    if npaths == 0 and pb == 0: continue
    if cb != comps or pb != 2 * npaths: mism += 1; print("MISMATCH", line, comps, npaths)
print(f"tested {tested} graphs: components of R_b(H) (b universal) vs R(H-b): mismatches = {mism}")
