#!/usr/bin/env python3
"""Region-level test of the bootstrap (BL): r regions, each a clique of equal size (self-loop), adjacency M
(M[i][i]=1).  A region i is addable at weight w iff (Mw)_i > |w|/2 (strict).  Seeds: a single region (3 units),
two adjacent regions (2+1), or three mutually adjacent regions (1+1+1).  BFS over integer weight vectors with
total <= WMAX.  Success: a state where every region is addable.  Graphs: all circulants C_r(S) with loops and
|N[i]| > r/2, r <= 9."""
import sys, itertools
from collections import deque

def circulant(r, S):
    M = [[0] * r for _ in range(r)]
    for i in range(r):
        M[i][i] = 1
        for s in S:
            M[i][(i + s) % r] = 1; M[i][(i - s) % r] = 1
    return M

def bfs(M, seed, WMAX):
    r = len(M)
    start = tuple(seed)
    seen = {start}; dq = deque([start])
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

if __name__ == '__main__':
    WMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    for r in range(5, 10):
        jumps = list(range(1, r // 2 + 1))
        for k in range(1, len(jumps) + 1):
            for S in itertools.combinations(jumps, k):
                M = circulant(r, S)
                deg = sum(M[0])
                if 2 * deg <= r: continue
                if deg == r: continue   # complete
                seeds = [[3 if i == 0 else 0 for i in range(r)]]
                nb = [j for j in range(r) if M[0][j] and j != 0]
                seeds.append([2 if i == 0 else (1 if i == nb[0] else 0) for i in range(r)])
                res = [bfs(M, sd, WMAX) for sd in seeds]
                print(f"r={r} S={S} |N[i]|={deg}: " + "; ".join(('OK ' + str(x[1])) if x[0] else ('FAIL(states=%d)' % x[1]) for x in res), flush=True)
