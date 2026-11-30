"""Try to resolve type-b anchored 2-opt instances (F, M, b) by: F-rotations (fixed end w) + base cases
(front in N(b), N(m1), N(mk)) + extraction (single vertex / block) recursively."""
import random, sys
from collections import deque
from functools import lru_cache
from gen2opt_adv import make_adv
from gen2opt import make

def resolve(adj, F, M, b, depth=0, maxdepth=8, stats=None):
    """F: tuple (front..w), M: tuple (m1..mk). returns rule name or None"""
    m1, mk = M[0], M[-1]
    k = len(M)
    if k <= 2: return 'k<=2'
    w = F[-1]
    if len(F) == 1: return 'CL(p=1)'
    good = adj[b] | adj[m1] | adj[mk]
    seen = {F}; dq = deque([F]); reach = []
    while dq:
        P = dq.popleft(); reach.append(P)
        if P[0] in good: return 'base'
        f = P[0]
        for j in range(2, len(P)):
            if P[j] in adj[f]:
                Q = P[:j][::-1] + P[j:]
                if Q not in seen: seen.add(Q); dq.append(Q)
    if depth >= maxdepth: return None
    for P in reach:
        f = P[0]
        idx = [i for i in range(1, k-1) if M[i] in adj[f]]
        for i in idx:
            for j in idx:
                if j < i: continue
                # block M[i..j] extracted; chord M[i-1] ~ M[j+1]
                if M[j+1] in adj[M[i-1]]:
                    X = M[i:j+1]
                    Fn = tuple(X) + P   # (X, F) after both sides agree (X forward, f ~ m_i)
                    Mn = M[:i] + M[j+1:]
                    r = resolve(adj, Fn, Mn, b, depth+1, maxdepth)
                    if r: return 'extract(%d..%d)>' % (i, j) + r
    return None

if __name__ == '__main__':
    n, p, k, trials, seed = map(int, sys.argv[1:6]); extra = float(sys.argv[6]); adv = int(sys.argv[7])
    rng = random.Random(seed)
    res = {}
    for t in range(trials):
        adj = make_adv(n, p, k, rng, extra) if adv else make(n, p, k, rng, extra)
        if adj is None: continue
        F = tuple(range(p)); M = tuple(range(p, p+k)); b = n-1
        r = resolve(adj, F, M, b)
        key = 'unresolved' if r is None else r.split('>')[0].split('(')[0]
        res[key] = res.get(key, 0) + 1
    print(res)
