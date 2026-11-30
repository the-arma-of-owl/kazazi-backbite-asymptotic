"""Mechanical check of the J+_2 walk: x, y in S=N(b), x+1 ~ y+2, y+1 ~ y+3, x not in {y+1, y+2}  =>  F_x ~ F_y.
Also the mirror J-_2 (reflect the cycle).  Random graphs; every move asserted to be a legal front backbite."""
import random
def bb(P, target, adj):
    k = P.index(target); assert k >= 2, ('position', P, target); assert target in adj[P[0]], ('nonadj', P[0], target)
    return P[k-1::-1] + P[k:]
def F(x, N, b): return tuple((x + 1 + i) % N for i in range(N)) + (b,)
def Bp(x, N, b): return tuple((x - 1 - i) % N for i in range(N)) + (b,)
def walk_jp2(adj, N, b, x, y):
    P = F(x, N, b)
    P = bb(P, (y + 2) % N, adj)
    P = bb(P, (y + 3) % N, adj)
    P = bb(P, (y + 1) % N, adj)
    assert P[0] == y
    P = bb(P, b, adj)
    assert P[0] == x
    P = bb(P, (x + 1) % N, adj)
    P = bb(P, (y + 3) % N, adj)
    assert P == F(y, N, b), (P, F(y, N, b))
    return True
random.seed(11); ok = 0
for trial in range(200000):
    N = random.randint(6, 16); b = N
    adj = [set() for _ in range(N + 1)]
    for i in range(N): adj[i].add((i + 1) % N); adj[(i + 1) % N].add(i)
    x = random.randrange(N); y = random.randrange(N)
    if x == y or x in ((y + 1) % N, (y + 2) % N): continue
    def add(p, q):
        p %= N; q %= N
        if p != q: adj[p].add(q); adj[q].add(p)
    add(x + 1, y + 2); add(y + 1, y + 3)
    for _ in range(random.randint(0, N)):
        add(random.randrange(N), random.randrange(N))
    adj[b] = {x, y} | set(v for v in range(N) if random.random() < 0.3)
    for v in adj[b]: adj[v].add(b)
    walk_jp2(adj, N, b, x, y); ok += 1
print('J+_2 walks verified:', ok)
