"""Consistency check of 'RL_v1 for odd n': for type-v instances (C = (v)) on odd n, the twins are connected
already in R_v(G - b) (moves that never use b), as RL_b in the Dirac graph G - b predicts."""
import random, sys
from collections import Counter
from typev import make_v
from gen2opt import rbwalk
n, trials, seed, adv = map(int, sys.argv[1:5])
rng = random.Random(seed); C = Counter()
for t in range(trials):
    p = rng.randint(1, n - 4); k = n - 2 - p
    pass
    adj = make_v(n, p, k, rng, 0.1, adv=bool(adv))
    if adj is None: C['none'] += 1; continue
    b = n - 1
    if any(len(adj[x]) < (n + 1) // 2 for x in range(n)): C['notdirac'] += 1; continue
    # H = G - b on vertices 0..n-2; the instance ends at v = p+k (T = (v) only when p+k == n-2)
    if p + k != n - 2: C['longtail'] += 1; continue
    H = [set(y for y in adj[x] if y != b) for x in range(n - 1)]
    F = list(range(p)); M = list(range(p, p + k)); v = p + k
    out = rbwalk(H, n - 1, F + M + [v], F + M[::-1] + [v], 4000000)
    C[out.split('\n')[0].split(' explored')[0][:12]] += 1
print(dict(C))
