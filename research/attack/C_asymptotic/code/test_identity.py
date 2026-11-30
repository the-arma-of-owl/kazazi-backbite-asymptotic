#!/usr/bin/env python3
"""(1) Check the coordinator's 3-move identity on J-paths of blow-ups F(m):
    P = A B C, A = w_1..w_i, B = w_{i+1}..w_{j-1}, w_i ~twin~ w_j, front w_1 ~ w_j
    R_{j-1}, R_{|B|}, R_{j-1}  ==>  A B^R C, every move a legal J-move (front ~ target, target pos >= 3).
(2) Front steering: if w_1 is not adjacent to w_j, BFS over the moves whose target lies at positions 3..i
    (they fix w_i, B, C) for a reachable front adjacent to w_j.
Usage: test_identity.py r m trials seed"""
import sys, random, itertools
import networkx as nx
from collections import deque

def blowup(F, m):
    V = [(c, k) for c in F for k in range(m)]
    adj = {v: set() for v in V}
    for (a, b) in F.edges():
        for x in range(m):
            for y in range(m):
                adj[(a, x)].add((b, y)); adj[(b, y)].add((a, x))
    return V, adj

def move(P, k):   # front backbite with target at 0-based index k (position k+1 >= 3)
    return P[:k][::-1] + P[k:]

def random_jpath(V, adj, b, rng, tries=2000):
    # randomized DFS with Warnsdorff-like ordering, path ends at b (built backwards from b)
    n = len(V)
    for _ in range(tries):
        path = [b]; used = {b}
        ok = True
        while len(path) < n:
            last = path[-1]
            cand = [u for u in adj[last] if u not in used]
            if not cand: ok = False; break
            rng.shuffle(cand)
            cand.sort(key=lambda u: len([w for w in adj[u] if w not in used]))
            u = cand[0] if rng.random() < 0.8 else rng.choice(cand)
            path.append(u); used.add(u)
        if ok: return path[::-1]
    return None

def legal(P, k, adj):
    return k >= 2 and P[k] in adj[P[0]]

def main():
    r, m, T, seed = map(int, sys.argv[1:5]); rng = random.Random(seed)
    stats = dict(identity_ok=0, identity_tests=0, steer_needed=0, steer_ok=0, steer_fail=0, fail_small_A=0)
    graphs = 0
    while graphs < T:
        F = nx.gnp_random_graph(r, rng.uniform(0.6, 0.9), seed=rng.randrange(10**9))
        if min(d for _, d in F.degree()) * 2 <= r: continue
        graphs += 1
        V, adj = blowup(F, m); b = rng.choice(V)
        P = random_jpath(V, adj, b, rng)
        if P is None: continue
        N = len(P); pos = {v: t for t, v in enumerate(P)}
        for i in range(1, N - 1):            # 0-based index of w_i (position i+1)
            for j in range(i + 2, N):        # w_j, |B| = j-i-1 >= 1
                if P[i][0] != P[j][0]: continue
                wj = P[j]
                if wj in adj[P[0]]:
                    stats['identity_tests'] += 1
                    Q = P; ok = True
                    for k in (j, j - i - 1, j):   # target indices (0-based): R_{j-1}: target index j-1? see below
                        pass
                    # R_{j-1}: reverse first j elements? positions 1..j-1 (1-based) = indices 0..j-2? We use 0-based:
                    # w_1..w_{j-1} are indices 0..j-1 if w_j has index j.  Reversal of indices 0..j-1, target index j.
                    seq = [j, j - i - 1, j]
                    for k in seq:
                        if k <= 1 or not legal(Q, k, adj):
                            if k == 1 and seq.index(k) == 1:   # |B| = 1: middle step is the identity
                                continue
                            ok = False; break
                        Q = move(Q, k)
                    target = P[:i + 1] + P[i + 1:j][::-1] + P[j:]
                    if ok and Q == target: stats['identity_ok'] += 1
                    elif ok: print("MISMATCH", P, i, j); return
                    else: print("ILLEGAL", i, j); return
                else:
                    stats['steer_needed'] += 1
                    # BFS over prefix states: moves with target index in 2..i keep indices >= i fixed
                    start = tuple(P[:i + 1]); seen = {start}; dq = deque([start]); found = False
                    while dq and not found:
                        A = dq.popleft()
                        if A[0] in adj[wj]: found = True; break
                        for k in range(2, i + 1):
                            if A[k] in adj[A[0]]:
                                Bq = A[:k][::-1] + A[k:]
                                if Bq not in seen: seen.add(Bq); dq.append(Bq)
                        if len(seen) > 200000: break
                    if found: stats['steer_ok'] += 1
                    else:
                        stats['steer_fail'] += 1
                        if i + 1 <= 3: stats['fail_small_A'] += 1
    print(f"r={r} m={m} graphs={graphs}: {stats}")

if __name__ == '__main__':
    main()
