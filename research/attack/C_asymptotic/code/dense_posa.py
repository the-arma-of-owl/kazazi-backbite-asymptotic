#!/usr/bin/env python3
"""Pósa-goodness at every vertex for random graphs with given n and minimum degree >= d (pgood mode 0, all anchors)."""
import sys, random, subprocess
sys.path.insert(0, '.')
from gtools import g6
n, d, T, seed = map(int, sys.argv[1:5]); rng = random.Random(seed)
lines = []
while len(lines) < T:
    p = rng.uniform(0.5, 0.75)
    E = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
    deg = [0] * n
    for i, j in E: deg[i] += 1; deg[j] += 1
    if min(deg) >= d and min(deg) <= d + 1: lines.append(g6(n, E))
out = subprocess.run(['./pgood', '0'], input='\n'.join(lines) + '\n', capture_output=True, text=True).stdout
bad = [l for l in out.splitlines() if 'BAD' in l]
print(f"n={n} mindeg in [{d},{d+1}] graphs={T}: anchors BAD = {len(bad)}")
for l in bad[:10]: print(l)
print(out.splitlines()[-1])
