import random, sys
sys.path.insert(0, '.')
from h2test import dirac_min, rand_ham_path_end, scramble, connected
rng = random.Random(2); n = 10; found = 0; done = 0
while done < 150 and found < 2:
    adj = dirac_min(n, rng)
    if min(len(adj[v]) for v in adj) < n//2: continue
    b = rng.randrange(n); X = rand_ham_path_end(adj, b, rng, n)
    if X is None: continue
    X = scramble(X, adj, rng)
    c = [(p, k, n-1-p-k) for p in range(1, n-1) for k in range(2, n-1-p) if n-1-p-k >= 2
         and X[p-1] in adj[X[p+k-1]] and X[p] in adj[X[p+k]]]
    if not c: continue
    p, k, t = rng.choice(c); Y = X[:p] + X[p:p+k][::-1] + X[p+k:]; done += 1
    for j in range(1, t+2):
        L = p+k+j if j <= t else n
        sub = set(X[:L]); a2 = {v: adj[v] & sub for v in sub}
        if connected(X[:L], Y[:L], a2): break
    if j >= 3:
        found += 1
        print('minj', j, 'p k t', p, k, t, 'X', X, 'b', X[-1])
        print('edges', sorted((u, v) for u in adj for v in adj[u] if u < v))
        print('degrees', [len(adj[v]) for v in range(n)])
