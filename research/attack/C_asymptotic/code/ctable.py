#!/usr/bin/env python3
"""Goodness table for cycle blow-ups C_k[s] (classes 0..k-1 cyclic, W_i ~ W_{i+1}), one vertex per class.
Usage: ctable.py NMIN NMAX KLIST shard nshards"""
import sys, itertools, subprocess
sys.path.insert(0, '.')
from gtools import blowup, g6
nmin, nmax = int(sys.argv[1]), int(sys.argv[2]); ks = list(map(int, sys.argv[3].split(',')))
shard, nsh = int(sys.argv[4]), int(sys.argv[5])
jobs = []
for k in ks:
    for s in itertools.product(range(1, nmax + 1), repeat=k):
        if not (nmin <= sum(s) <= nmax): continue
        # canonical under rotation/reflection
        rots = [s[r:] + s[:r] for r in range(k)]
        cands = rots + [tuple(reversed(x)) for x in rots]
        if s != min(cands): continue
        jobs.append(s)
jobs.sort(key=lambda s: (sum(s), len(s), s))
for idx, s in enumerate(jobs):
    if idx % nsh != shard: continue
    k = len(s)
    n, E, cls = blowup(list(s), [(i, (i + 1) % k) for i in range(k)])
    g = g6(n, E); res = []
    for i, c in enumerate(cls):
        b = c[0]
        out = subprocess.run(['./pgood', '0', str(b)], input=g + '\n', capture_output=True, text=True).stdout
        line = [l for l in out.split('\n') if l.startswith(f'b={b}')][0]
        res.append('G' if 'GOOD' in line else ('-' if 'no J-Ham' in line else 'B'))
    print(' '.join(map(str, s)), '|', ''.join(res), flush=True)
