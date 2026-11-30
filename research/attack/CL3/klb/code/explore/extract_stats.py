import random, sys
from collections import deque, Counter
from gen2opt_adv import make_adv
def first_extractions(adj, F, M, b):
    m1, mk = M[0], M[-1]; k = len(M)
    good = adj[b] | adj[m1] | adj[mk]
    seen = {F}; dq = deque([F]); reach = []
    while dq:
        P = dq.popleft(); reach.append(P)
        if P[0] in good: return 'base', None
        f = P[0]
        for j in range(2, len(P)):
            if P[j] in adj[f]:
                Q = P[:j][::-1] + P[j:]
                if Q not in seen: seen.add(Q); dq.append(Q)
    types = Counter()
    fr0 = F[0]
    for P in reach:
        f = P[0]
        idx = [i for i in range(1, k-1) if M[i] in adj[f]]
        for i in idx:
            for j in idx:
                if j >= i and M[j+1] in adj[M[i-1]]:
                    t = ('single' if i == j else 'block') + ('-m1' if i == 1 else '') + ('-mk' if j == k-2 else '') + ('-origfront' if f == fr0 else '')
                    types[t] += 1
    return 'extract', types
n, p, k, trials, seed = map(int, sys.argv[1:6]); extra = float(sys.argv[6])
rng = random.Random(seed)
agg = Counter(); nfront0 = 0; tot = 0
for t in range(trials):
    adj = make_adv(n, p, k, rng, extra)
    if adj is None: continue
    r, types = first_extractions(adj, tuple(range(p)), tuple(range(p, p+k)), n-1)
    tot += 1
    if types:
        for key in types: agg[key] += 1
        if any('origfront' in x for x in types): nfront0 += 1
print('instances', tot, 'with extraction at the original front', nfront0)
for key, v in agg.most_common(): print('  ', key, v)
