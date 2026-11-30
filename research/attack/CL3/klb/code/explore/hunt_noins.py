"""Local search for type-b 2-opt instances where neither base nor insertion applies at any F-rotation front."""
import random, sys
from collections import deque
from gen2opt_adv import make_adv
from gen2opt import rbwalk
from hunt_noext import fronts, required
def score(adj, n, p, k):
    b = n-1; M = list(range(p, p+k)); m1, mk = M[0], M[-1]
    fr = set(P[0] for P in fronts(adj, tuple(range(p))))
    base = sum(1 for f in fr if f in adj[b] or f in adj[m1] or f in adj[mk])
    ins = sum(1 for f in fr for i in range(k-1) if M[i] in adj[f] and M[i+1] in adj[f])
    return base, ins
def hunt(n, p, k, rng, iters=30000, restrict=True):
    adj = None
    while adj is None: adj = make_adv(n, p, k, rng, 0.1)
    req = required(n, p, k); h = (n+1)//2
    forb = set()
    cur = score(adj, n, p, k); curv = cur[0]*100 + cur[1]
    for it in range(iters):
        if curv == 0: return adj
        a, c = rng.sample(range(n), 2); e = frozenset((a, c))
        if e in req or e in forb: continue
        if c in adj[a]:
            if len(adj[a]) <= h or len(adj[c]) <= h: continue
            adj[a].discard(c); adj[c].discard(a); add = False
        else:
            adj[a].add(c); adj[c].add(a); add = True
        s = score(adj, n, p, k); v = s[0]*100 + s[1]
        if v <= curv or rng.random() < 0.01: cur, curv = s, v
        else:
            if add: adj[a].discard(c); adj[c].discard(a)
            else: adj[a].add(c); adj[c].add(a)
    return None
if __name__ == '__main__':
    n, p, k, tries, seed = map(int, sys.argv[1:6])
    rng = random.Random(seed); found = 0
    for t in range(tries):
        adj = hunt(n, p, k, rng)
        if adj is None: continue
        found += 1
        F = list(range(p)); M = list(range(p, p+k)); b = n-1
        print('NOINS instance', t)
        for v in range(n): print('  ', v, sorted(adj[v]))
        print(rbwalk(adj, n, F + M + [b], F + M[::-1] + [b], 40000000)); sys.stdout.flush()
        if found >= 2: break
    print('found', found, 'of', tries)
