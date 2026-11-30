"""Type v1 coarse game: can mu (block B contracted) reach the front using
 (a) twin-preserving front backbites in G_B, and (b) RL_b block reversals before b (blocks = unions of coarse items)?"""
import random, sys
from collections import deque, Counter
from typev import make_v
def game(adj, n, p, k, use_rlb):
    b = n-1; M = list(range(p, p+k)); m1, mk = M[0], M[-1]; v = p+k
    D = adj[m1] & adj[mk]
    MU = -1
    def nb(x, y):
        if x == MU: return y in D
        if y == MU: return x in D
        return y in adj[x]
    start = tuple(range(p)) + (MU, v, b)
    seen = {start}; dq = deque([start])
    while dq:
        P = dq.popleft()
        if P[0] == MU or (use_rlb and P[-2] == MU): return True
        L = len(P); f = P[0]
        for j in range(2, L):
            if nb(f, P[j]):
                Q = P[:j][::-1] + P[j:]
                if Q not in seen: seen.add(Q); dq.append(Q)
        if use_rlb:
            # reverse a block P[a..L-2] (directly before b), a >= 1, double adjacency w.r.t. P[a-1] and b
            for a in range(1, L-1):
                x, y, pr = P[a], P[L-2], P[a-1]
                if a == L-2: continue
                if nb(pr, x) and nb(pr, y) and nb(b, x) and nb(b, y):
                    Q = P[:a] + P[a:L-1][::-1] + (b,)
                    if Q not in seen: seen.add(Q); dq.append(Q)
        if len(seen) > 300000: return None
    return False
n, p, k, trials, seed, adv = map(int, sys.argv[1:7])
rng = random.Random(seed); C = Counter()
for t in range(trials):
    adj = make_v(n, p, k, rng, 0.1, adv=bool(adv))
    if adj is None: continue
    a = game(adj, n, p, k, False); ab = game(adj, n, p, k, True)
    C[(a, ab)] += 1
print(dict(C))
