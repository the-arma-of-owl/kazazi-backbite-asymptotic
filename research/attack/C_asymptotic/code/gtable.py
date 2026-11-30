#!/usr/bin/env python3
"""Compute the table G(s,i) = [the vertices of class W_i are Posa-good in J(s)] for all size vectors s
(k classes, T_k = path 1..k + edge {k-2,k}; k=3 is the triangle) with |s| <= NMAX, one representative
vertex per class, using pgood (exhaustive backward BFS over all (n-1)! orderings).
Usage: gtable.py NMIN NMAX KLIST shard nshards > out"""
import sys, itertools, subprocess
sys.path.insert(0, '.')
from gtools import J, g6
nmin, nmax = int(sys.argv[1]), int(sys.argv[2]); ks = list(map(int, sys.argv[3].split(',')))
shard, nsh = int(sys.argv[4]), int(sys.argv[5])
jobs = []
for k in ks:
    for s in itertools.product(range(1, nmax + 1), repeat=k):
        if not (nmin <= sum(s) <= nmax): continue
        jobs.append(s)
jobs.sort(key=lambda s: (sum(s), len(s), s))
for idx, s in enumerate(jobs):
    if idx % nsh != shard: continue
    n, E, cls = J(list(s))
    g = g6(n, E)
    res = []
    for i, c in enumerate(cls):
        b = c[0]
        out = subprocess.run(['./pgood', '0', str(b)], input=g + '\n', capture_output=True, text=True).stdout
        line = [l for l in out.split('\n') if l.startswith(f'b={b}')][0]
        if 'GOOD' in line: res.append('G')
        elif 'no J-Ham' in line: res.append('-')
        else: res.append('B')
    print(' '.join(map(str, s)), '|', ''.join(res), flush=True)
