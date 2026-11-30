"""Exhaustive check of the 2-piece MJ walk on the MINIMAL graph (cycle + the 4 required chords + b ~ x, y):
all N <= Nmax, x = 0, all y, all splits q, all ordered pairs of distinct u1, u2 in [y, x-1]."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from verify_multipiece import walk
Nmax = int(sys.argv[1]); cnt = 0
for N in range(4, Nmax + 1):
    b = N; x = 0
    for m in range(2, N - 1):               # |W| = m >= 2 (two nonempty pieces), |P| = N - m >= 2
        y = (x + m + 1) % N
        W = [(x + 1 + i) % N for i in range(m)]
        Pedges = [(y + i) % N for i in range(N - m - 1)]
        for qi in range(m - 1):              # first piece W[0..qi], second W[qi+1..m-1]
            pieces = [(W[0], W[qi]), (W[qi + 1], W[m - 1])]
            for u1 in Pedges:
                for u2 in Pedges:
                    if u1 == u2: continue
                    adj = [set() for _ in range(N + 1)]
                    def add(p, q):
                        if p != q: adj[p].add(q); adj[q].add(p)
                    for i in range(N): add(i, (i + 1) % N)
                    add(pieces[0][1], u1); add(pieces[0][0], (u1 + 1) % N)
                    add(pieces[1][1], u2); add(pieces[1][0], (u2 + 1) % N)
                    add(x, b); add(y, b)
                    walk(adj, N, b, x, y, pieces, [u1, u2]); cnt += 1
print('exhaustive 2-piece MJ walks verified on minimal graphs, N <=', Nmax, ':', cnt)
