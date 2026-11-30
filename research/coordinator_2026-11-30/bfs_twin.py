import sys
from collections import deque
def moves(P, adj):
    f = P[0]; n = len(P)
    for i in range(2, n):
        if P[i] in adj[f]:
            yield (P[i-1::-1] + P[i:]), P[i]
def bfs(X, Y, adj):
    X = tuple(X); Y = tuple(Y)
    prev = {X: None}; q = deque([X])
    while q:
        P = q.popleft()
        if P == Y: break
        for Q, z in moves(P, adj):
            Q = tuple(Q)
            if Q not in prev:
                prev[Q] = (P, z); q.append(Q)
    if Y not in prev: return None
    path = []; P = Y
    while prev[P] is not None:
        Pp, z = prev[P]; path.append((Pp, z)); P = Pp
    path.reverse(); return path + [(Y, None)]
def kbip(h):
    n = 2*h; adj = {v: set() for v in range(n)}
    for u in range(n):
        for v in range(n):
            if (u - v) % 2: adj[u].add(v)
    return adj
if __name__ == '__main__':
    h = int(sys.argv[1]); p = int(sys.argv[2]); k = int(sys.argv[3])
    n = 2*h; adj = kbip(h)
    X = list(range(n))  # b = n-1 (odd -> U side), front 0 in W
    A = X[:p]; B = X[p:p+k]; C = X[p+k:n-1]
    Xp = A + B[::-1] + C + [n-1]
    path = bfs(X, Xp, adj)
    print('n', n, 'p', p, 'k', k, 't', len(C), 'dist', None if path is None else len(path)-1)
    for P, z in path:
        print(' '.join('%2d' % v for v in P), '  -> target', z)
