#!/usr/bin/env python3
"""Region-level bootstrap WITHOUT self-loops (regions = independent sets of equal size):
region i addable at w iff (Mw)_i > |w|/2 (strict), M without diagonal.  Seeds: a triangle of regions (1+1+1),
or (2,2,2) on a triangle.  Circulants C_r(S) with |N(i)| > r/2, plus random graphs with min degree > r/2."""
import sys, itertools, random
from collections import deque

def circulant(r, S):
    M = [[0] * r for _ in range(r)]
    for i in range(r):
        for s in S:
            M[i][(i + s) % r] = 1; M[i][(i - s) % r] = 1
    return M

def bfs(M, seed, WMAX):
    r = len(M); start = tuple(seed); seen = {start}; dq = deque([start])
    while dq:
        w = dq.popleft(); tot = sum(w)
        Mw = [sum(M[i][j] * w[j] for j in range(r)) for i in range(r)]
        add = [2 * Mw[i] > tot for i in range(r)]
        if all(add): return True, w
        if tot >= WMAX: continue
        for i in range(r):
            if add[i]:
                v = list(w); v[i] += 1; v = tuple(v)
                if v not in seen: seen.add(v); dq.append(v)
    return False, len(seen)

def triangles(M):
    r = len(M)
    return [(a, b, c) for a in range(r) for b in range(a + 1, r) for c in range(b + 1, r) if M[a][b] and M[a][c] and M[b][c]]

if __name__ == '__main__':
    WMAX = int(sys.argv[1]); rng = random.Random(1)
    graphs = []
    for r in range(5, 11):
        for k in range(1, r // 2 + 1):
            for S in itertools.combinations(range(1, r // 2 + 1), k):
                M = circulant(r, S); deg = sum(M[0])
                if 2 * deg > r and deg < r - 1: graphs.append((f"C_{r}{S}", M))
    for r in (8, 9, 10):
        for t in range(6):
            while True:
                M = [[0] * r for _ in range(r)]
                for a in range(r):
                    for b in range(a + 1, r):
                        if rng.random() < 0.62: M[a][b] = M[b][a] = 1
                if min(sum(row) for row in M) * 2 > r and min(sum(row) for row in M) < r - 1: break
            graphs.append((f"rand r={r} #{t}", M))
    for name, M in graphs:
        Ts = triangles(M)
        if not Ts: print(name, "no triangle"); continue
        res = []
        for T in Ts[:4]:
            seed = [1 if i in T else 0 for i in range(len(M))]
            ok, info = bfs(M, seed, WMAX)
            res.append('OK' if ok else 'FAIL')
        print(f"{name:18s} deg={min(sum(r) for r in M)}/{len(M)}: {' '.join(res)}", flush=True)
