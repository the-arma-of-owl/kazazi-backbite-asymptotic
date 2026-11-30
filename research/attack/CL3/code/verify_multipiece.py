"""Mechanical check of the multi-piece insertion join J^(k):
x, y in S, W = [x+1, y-1] split into consecutive nonempty pieces W_1..W_k (W_i = [p_i, q_i], p_1 = x+1, q_k = y-1),
P = [y, x].  Distinct edges e_i = (u_i, u_i+1) of P (u_i in [y, x-1]), in ANY order, with u_i ~ q_i and p_i ~ u_i+1.
Claim: F_x ~ B_y in R_b(G) by the explicit walk: for i = 1..k: [front -> target u_i+1 (successor of u_i in the
current path)], [front -> target q_i];  then [y -> b];  then for i = 1..k: [front -> p_i], [front -> u_i].
Every move is asserted to be a legal front backbite (target position >= 3, adjacency).  When a move is impossible
because the target is at position 2 (degenerate cases), the move is skipped iff the path already has the expected
front.  Random graphs."""
import random, sys
def bb(P, target, adj):
    k = P.index(target)
    assert k >= 2, ('position', k)
    assert target in adj[P[0]], ('nonadj', P[0], target)
    return P[k-1::-1] + P[k:]
def F(x, N, b): return tuple((x + 1 + i) % N for i in range(N)) + (b,)
def Bp(x, N, b): return tuple((x - 1 - i) % N for i in range(N)) + (b,)
def walk(adj, N, b, x, y, pieces, us):
    P = F(x, N, b)
    for (p, q), u in zip(pieces, us):
        assert P[0] == p, ('front should be p_i', P[0], p)
        succ = P[P.index(u) + 1]
        assert succ == (u + 1) % N
        P = bb(P, succ, adj)
        assert P[0] == u
        # now cut: target q
        if P.index(q) == 1:
            # front u is already followed by W_i^R: legal only as the last insertion with u = y (nothing to cut)
            assert u == y and (p, q) == pieces[-1], ('unexpected degenerate cut', u, y)
            continue
        P = bb(P, q, adj)
    assert P[0] == y, ('front y', P[0], y)
    P = bb(P, b, adj)
    assert P[0] == x
    for (p, q), u in zip(pieces, us):
        k = P.index(p)
        if k == 1:
            # front is already u_i + 1 directly followed by p_i (happens iff the prefix before p_i is just u_i+1)
            assert P[0] == (u + 1) % N, ('degenerate p but front is not u+1', P[0], u + 1)
        else:
            P = bb(P, p, adj)
            assert P[0] == (u + 1) % N, ('front u+1', P[0], u + 1)
        P = bb(P, u, adj)
    assert P == Bp(y, N, b), (P, Bp(y, N, b))
    return True
if __name__ == "__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
    ok = 0; degen = 0; trials = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
    for tr in range(trials):
        N = random.randint(6, 18); b = N
        x = random.randrange(N); m = random.randint(1, N - 3)   # |W| = m, P has N - m >= 3 vertices
        y = (x + m + 1) % N
        W = [(x + 1 + i) % N for i in range(m)]
        k = random.randint(1, m)
        cutpos = sorted(random.sample(range(1, m), k - 1)) if k > 1 else []
        bounds = [0] + cutpos + [m]
        pieces = [(W[bounds[i]], W[bounds[i + 1] - 1]) for i in range(k)]
        Pv = [(y + i) % N for i in range(N - m)]          # y .. x
        edges = Pv[:-1]                                     # u in [y, x-1]
        if len(edges) < k: continue
        us = random.sample(edges, k)
        adj = [set() for _ in range(N + 1)]
        def add(p, q):
            if p != q: adj[p].add(q); adj[q].add(p)
        for i in range(N): add(i, (i + 1) % N)
        for (p, q), u in zip(pieces, us): add(u, q); add(p, (u + 1) % N)
        for _ in range(random.randint(0, N)): add(random.randrange(N), random.randrange(N))
        Sset = {x, y} | {v for v in range(N) if random.random() < 0.3 and v not in W}
        for v in Sset: add(v, b)
        try:
            walk(adj, N, b, x, y, pieces, us); ok += 1
        except Exception as e:
            if 'degenerate' in str(e): degen += 1
            else: raise
    print('multi-piece walks verified:', ok, ' degenerate (skipped):', degen)
