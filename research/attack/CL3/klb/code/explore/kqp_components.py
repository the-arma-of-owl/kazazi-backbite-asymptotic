"""Components of R_v(K_{Q,P}), |P| = |Q| + 1, v in P (paths alternate P,Q,...,P and end at v)."""
import itertools, sys
from collections import deque
def comps(q):
    Q = list(range(q)); P = list(range(q, 2 * q + 1)); v = P[-1]
    adj = {x: set(P) if x in Q else set(Q) for x in Q + P}
    paths = []
    for pp in itertools.permutations(P[:-1]):
        for qq in itertools.permutations(Q):
            path = []
            for i in range(q): path += [pp[i], qq[i]]
            paths.append(tuple(path + [v]))
    seen = {}; nc = 0
    for s in paths:
        if s in seen: continue
        nc += 1; seen[s] = nc; dq = deque([s])
        while dq:
            X = dq.popleft(); f = X[0]
            for j in range(2, len(X)):
                if X[j] in adj[f]:
                    Y = X[:j][::-1] + X[j:]
                    if Y not in seen: seen[Y] = nc; dq.append(Y)
    sizes = {}
    for c in seen.values(): sizes[c] = sizes.get(c, 0) + 1
    return len(paths), nc, sorted(sizes.values())
for q in range(1, int(sys.argv[1]) + 1):
    print('q=%d m=%d' % (q, 2 * q + 1), comps(q))
