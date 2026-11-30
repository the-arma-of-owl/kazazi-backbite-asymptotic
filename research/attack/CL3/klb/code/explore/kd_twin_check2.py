"""Same instances as kd_twin_check.py, but in G = H + b with b adjacent to every vertex of H of degree (m-1)/2
(G is Dirac on n = m+1 vertices). Compare: twins connected in R_v(H)?  in R_b(G)?"""
import random, sys
from collections import Counter
from gen2opt import rbwalk
from kd_twin_check import ham_path_end
m, trials, seed, pin = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
rng = random.Random(seed); C = Counter()
for t in range(trials):
    q = (m - 1) // 2; Q = list(range(q)); P = list(range(q, m))
    adj = [set() for _ in range(m)]
    for x in Q:
        for y in P: adj[x].add(y); adj[y].add(x)
    for i in range(m):
        for j in range(i + 1, m):
            if rng.random() < pin and j not in adj[i]: adj[i].add(j); adj[j].add(i)
    v = rng.choice(P)
    X = ham_path_end(adj, m, v, rng)
    if X is None: continue
    opts = [a for a in range(1, m - 2) if X[a - 1] in adj[X[m - 2]] and X[a] in adj[v]]
    if not opts: continue
    a = rng.choice(opts); Xp = X[:a] + X[a:m - 1][::-1] + [v]
    inH = not rbwalk(adj, m, X, Xp, 4000000).startswith('unreach')
    b = m; G = [set(s) for s in adj] + [set()]
    for x in range(m):
        if len(adj[x]) == (m - 1) // 2 or x == v: G[x].add(b); G[b].add(x)
    while len(G[b]) < (m + 1) // 2:
        x = rng.choice([y for y in range(m) if y not in G[b]]); G[x].add(b); G[b].add(x)
    assert all(len(G[x]) >= (m + 1) // 2 for x in range(m + 1))
    inG = not rbwalk(G, m + 1, X + [b], Xp + [b], 4000000).startswith('unreach')
    C[(inH, inG)] += 1
print('(in R_v(H), in R_b(G)):', dict(C))
