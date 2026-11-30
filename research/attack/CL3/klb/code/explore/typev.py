"""Type-v RL_S instances: Z=(F,M,T,b), Z'=(F,M^R,T,b), w=last(F), v=first(T) in D=N(m1)&N(mk), v~b.
F = 0..p-1, M = p..p+k-1, T = p+k..n-2, b = n-1.  Adversarial: F-w avoids b, v, m1, mk."""
import random, sys
from collections import deque, Counter
from gen2opt import rbwalk
def make_v(n, p, k, rng, extra=0.1, adv=True):
    adj = [set() for _ in range(n)]
    def add(a, c):
        if a != c: adj[a].add(c); adj[c].add(a)
    b = n-1; F = list(range(p)); M = list(range(p, p+k)); T = list(range(p+k, n-1))
    Z = F + M + T + [b]
    for a, c in zip(Z, Z[1:]): add(a, c)
    w, m1, mk, v = F[-1], M[0], M[-1], T[0]
    add(w, mk); add(v, m1); add(v, b)
    forb = set()
    if adv:
        for x in F[:-1]:
            for s in (b, v, m1, mk): forb.add(frozenset((x, s)))
    allowed = [(a, c) for a in range(n) for c in range(a+1, n) if frozenset((a, c)) not in forb]
    rng.shuffle(allowed)
    for a, c in allowed:
        if rng.random() < extra: add(a, c)
    h = (n+1)//2
    for it in range(100000):
        lows = [x for x in range(n) if len(adj[x]) < h]
        if not lows: return adj
        x = rng.choice(lows)
        cands = [u for u in range(n) if u != x and u not in adj[x] and frozenset((u, x)) not in forb]
        if not cands: return None
        cands.sort(key=lambda u: len(adj[u]) + 2*rng.random())
        add(x, cands[0])
    return None
if __name__ == '__main__':
    n, p, k, trials, seed = map(int, sys.argv[1:6])
    rng = random.Random(seed); C = Counter(); shown = 0
    for t in range(trials):
        adj = make_v(n, p, k, rng)
        if adj is None: C['none'] += 1; continue
        F = list(range(p)); M = list(range(p, p+k)); T = list(range(p+k, n-1)); b = n-1
        out = rbwalk(adj, n, F + M + T + [b], F + M[::-1] + T + [b], 40000000)
        first = out.split('\n')[0]
        C[first.split(' explored')[0]] += 1
        if shown < 2 and first.startswith('dist'):
            shown += 1; print('instance', t); print(out)
    print(C)
