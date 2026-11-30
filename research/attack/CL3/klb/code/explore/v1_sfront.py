"""Type v1: fronts f* in S where none of F1 (f*~v), F3 (v~w), F5 (v ~ consecutive B pair), F6 (v ~ consecutive A* pair)
holds.  Count and show the neighbourhood of v in such cases."""
import random, sys
from collections import deque, Counter
from typev import make_v
rng = random.Random(int(sys.argv[2])); C = Counter(); shown = 0
for t in range(int(sys.argv[1])):
    n = rng.choice([10, 12, 14]); k = rng.choice([3, 5, 7]); p = n - 2 - k
    if p < 2: continue
    adj = make_v(n, p, k, rng, rng.choice([0.0, 0.1]), adv=False)
    if adj is None: continue
    b = n-1; A = list(range(p)); M = list(range(p, p+k)); v = p+k; w = p-1
    seen = {tuple(A)}; dq = deque([tuple(A)]); R = []
    while dq:
        Aa = dq.popleft(); R.append(Aa); f = Aa[0]
        for j in range(2, len(Aa)):
            if Aa[j] in adj[f]:
                A2 = Aa[:j][::-1] + Aa[j:]
                if A2 not in seen: seen.add(A2); dq.append(A2)
    for Aa in R:
        f = Aa[0]
        if f not in adj[b]: continue
        C['S-fronts'] += 1
        F1 = v in adj[f]; F3 = w in adj[v]
        F5 = any(M[i] in adj[v] and M[i+1] in adj[v] for i in range(k-1))
        F6 = any(Aa[i] in adj[v] and Aa[i+1] in adj[v] for i in range(p-1))
        if not (F1 or F3 or F5 or F6):
            C['bad'] += 1
            if shown < 3:
                shown += 1
                print('n', n, 'p', p, 'k', k, 'deg v', len(adj[v]), 'N(v) in B', [M.index(x)+1 for x in adj[v] if x in M], 'N(v) in A*', [Aa.index(x)+1 for x in adj[v] if x in Aa])
print(dict(C))
