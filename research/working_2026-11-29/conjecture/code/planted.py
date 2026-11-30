# planted near-bipartite random graphs with delta >= ceil(n/2): dense A-B, sparse inside, thinned to delta-critical
import sys, random
sys.path.insert(0, __file__.rsplit('/', 1)[0]); from g6util import g6
n = int(sys.argv[1]); cnt = int(sys.argv[2]); rng = random.Random(int(sys.argv[3]))
t = (n+1)//2; out=set()
while len(out) < cnt:
    a = rng.choice([t-2, t-1, t-1, t, t]) if n % 2 else rng.choice([t-1, t, t, t+1])
    a = max(2, min(n-2, a)); A = list(range(a)); B = list(range(a, n))
    p = rng.choice([1.0, 0.95, 0.9, 0.8, 0.7])
    S = {(i, j) for i in A for j in B if rng.random() < p}
    d = [0]*n
    for x, y in S: d[x] += 1; d[y] += 1
    order = list(range(n)); rng.shuffle(order)
    for v in order:
        while d[v] < t:
            side = A if v < a else B
            pool = [u for u in side if u != v and (min(u, v), max(u, v)) not in S]
            if not pool or rng.random() < 0.15:
                pool = [u for u in range(n) if u != v and (min(u, v), max(u, v)) not in S]
            u = rng.choice(pool); e = (min(u, v), max(u, v)); S.add(e); d[u] += 1; d[v] += 1
    L = list(S); rng.shuffle(L)
    for x, y in L:
        if d[x] > t and d[y] > t and rng.random() < 0.9:
            S.discard((x, y)); d[x] -= 1; d[y] -= 1
    s = g6(n, sorted(S))
    if s not in out:
        out.add(s); print(s, f"planted_a{a}_p{p}")
