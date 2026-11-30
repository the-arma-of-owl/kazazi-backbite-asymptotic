"""For type-b 2-opt instances: BFS (depth<=D) from Z and Z'; find pairs (P from Z-side, P' from Z'-side) that are
twins w.r.t. a block of size < k (P' = P with a contiguous run reversed, run not at front, anchor excluded), or equal.
Report the minimal total depth and the patterns."""
import random, sys
from collections import deque
from gen2opt_adv import make_adv

def bfs(adj, start, D):
    dist = {start: 0}; par = {start: None}; dq = deque([start])
    while dq:
        P = dq.popleft()
        if dist[P] >= D: continue
        f = P[0]
        for j in range(2, len(P)):
            if P[j] in adj[f]:
                Q = P[:j][::-1] + P[j:]
                if Q not in dist: dist[Q] = dist[P] + 1; par[Q] = P; dq.append(Q)
    return dist, par

def twin_key_runs(P, kmax):
    """yield (key) for all reversals of runs of length < kmax (not at position 0, not including anchor)"""
    n = len(P)
    for a in range(1, n-1):
        for c in range(a+1, min(n-1, a+kmax-1)):   # run length c-a+1 in [2, kmax-1]
            yield P[:a] + P[a:c+1][::-1] + P[c+1:], (a, c)

def analyze(adj, n, p, k, D=3):
    F = list(range(p)); M = list(range(p, p+k)); b = n-1
    Z = tuple(F + M + [b]); Zp = tuple(F + M[::-1] + [b])
    dZ, pZ = bfs(adj, Z, D); dZp, pZp = bfs(adj, Zp, D)
    best = None
    for P, d1 in dZ.items():
        if P in dZp:
            tot = d1 + dZp[P]
            if best is None or tot < best[0]: best = (tot, 'merge', P, P, None)
        for Q, run in twin_key_runs(P, k):
            if Q in dZp:
                tot = d1 + dZp[Q]
                if best is None or tot < best[0]: best = (tot, 'twin', P, Q, run)
    return best

if __name__ == '__main__':
    n, p, k, trials, seed = map(int, sys.argv[1:6]); D = int(sys.argv[6]) if len(sys.argv) > 6 else 3
    rng = random.Random(seed)
    from collections import Counter
    C = Counter()
    for t in range(trials):
        adj = make_adv(n, p, k, rng, 0.1)
        if adj is None: continue
        best = analyze(adj, n, p, k, D)
        if best is None: C['none'] += 1; continue
        tot, kind, P, Q, run = best
        C[(kind, tot)] += 1
        if t < 4:
            print('inst', t, kind, 'total depth', tot, 'run', run, '\n   P ', P, '\n   Q ', Q)
    print(C)
