"""Verify Lemma J2 by explicit walks on random graphs.
Lemma J2: C=(0..N-1), x,y in S=N(b), a=x+1, c=y-1, W=[a,c] nonempty, t0 in [y+2, x-2] (so t0-1, t0+1 on the P-arc,
t0-1 != y, t0+1 != x), with c~t0-1, a~t0+1, and an edge e=(v,v+1) of C with v,v+1 in N(t0), e not incident to t0,
e not in {(x,a),(c,y)}. Then F_x ~ B_y via the explicit walk."""
import sys, random
sys.path.insert(0, '.')
from rbx import moves
def bb(P, target, adj):
    k = P.index(target); assert k >= 2 and target in adj[P[0]], ('bad move', P, target)
    return P[k-1::-1] + P[k:]
def ins_walk_to_lift(P, e, t0, adj):
    """from (t0, P...) [front attachment] to P with t0 inserted at e=(p_j,p_{j+1}) (consecutive in P, order as in P)"""
    seq = []
    cur = (t0,) + P
    j = P.index(e[0]); assert P[j+1] == e[1]
    cur = bb(cur, P[j+1], adj); seq.append(cur)
    if j >= 1:
        cur = bb(cur, t0, adj); seq.append(cur)
    return seq
def walkJ2(adj, N, b, x, y, t0, e):
    C = list(range(N)); a = (x + 1) % N; c = (y - 1) % N
    def arc(p, q):
        L = [p]; k = p
        while k != q: k = (k + 1) % N; L.append(k)
        return L
    Fx = tuple(arc(a, x)) + (b,)
    seq = [Fx]
    cur = bb(Fx, (t0 + 1) % N, adj); seq.append(cur)     # (t0, Q)
    Q = cur[1:]
    # orient e as it appears in Q
    i0 = Q.index(e[0]); i1 = Q.index(e[1])
    ee = (e[0], e[1]) if i1 == i0 + 1 else (e[1], e[0])
    assert Q.index(ee[1]) == Q.index(ee[0]) + 1
    for P in ins_walk_to_lift(Q, ee, t0, adj): seq.append(P); cur = P
    cur = bb(cur, c, adj); seq.append(cur)                 # front y
    assert cur[0] == y
    cur = cur[-2::-1] + (b,); seq.append(cur)              # reversal
    cur = bb(cur, a, adj); seq.append(cur)                 # rotate x -> a ; Z_e
    # now move t0 to the front: Z_e -> (t0, Z): reverse of ins_walk
    Z = tuple(v for v in cur if v != t0)
    j = Z.index(ee[0]) if Z.index(ee[0]) < Z.index(ee[1]) else Z.index(ee[1])
    # Z_e has t0 between Z[j] and Z[j+1]; inverse of ins_walk: if j>=1: bb at Z[0] -> t0 ; then bb at Z[j] -> Z[j+1]
    if j >= 1:
        cur = bb(cur, t0, adj); seq.append(cur)
    cur = bb(cur, Z[j + 1], adj); seq.append(cur)
    assert cur[0] == t0, cur
    cur = bb(cur, (t0 - 1) % N, adj); seq.append(cur)
    By = tuple(reversed(arc(y, c))) if False else None
    target = tuple([(y - 1 - k) % N for k in range(N)]) + (b,)
    assert cur == target, (cur, target)
    return seq
random.seed(7); checked = 0
for trial in range(20000):
    N = random.randint(8, 14); b = N
    adj = [set() for _ in range(N + 1)]
    for i in range(N): adj[i].add((i + 1) % N); adj[(i + 1) % N].add(i)
    p = random.uniform(0.15, 0.5)
    for i in range(N):
        for j in range(i + 2, N):
            if (i, j) != (0, N - 1) and random.random() < p: adj[i].add(j); adj[j].add(i)
    x, y = random.sample(range(N), 2)
    if (y - x) % N < 2: continue
    S = {x, y} | {v for v in range(N) if random.random() < 0.4}
    for v in S: adj[v].add(b); adj[b].add(v)
    a = (x + 1) % N; c = (y - 1) % N
    # candidate t0: P-arc [y, x] as a list; t0 = P[i] with 2 <= i <= len(P)-3
    Parc = [y]; k = y
    while k != x: k = (k + 1) % N; Parc.append(k)
    L = Parc[2:len(Parc) - 2]
    random.shuffle(L)
    for t0 in L:
        if t0 in S: continue
        adj[c].add((t0 - 1) % N); adj[(t0 - 1) % N].add(c)
        adj[a].add((t0 + 1) % N); adj[(t0 + 1) % N].add(a)
        adj[t0].discard(c); adj[c].discard(t0); adj[t0].discard(a); adj[a].discard(t0)
        if (c - t0) % N in (1, N - 1) or (a - t0) % N in (1, N - 1): continue
        es = [(v, (v + 1) % N) for v in range(N) if v != t0 and (v + 1) % N != t0 and v in adj[t0] and (v + 1) % N in adj[t0]
              and (v, (v + 1) % N) not in ((x, a), (c, y))]
        if not es: continue
        e = random.choice(es)
        seq = walkJ2(adj, N, b, x, y, t0, e)
        for P1, P2 in zip(seq, seq[1:]):
            assert any(R == P2 for R, kk in moves(P1, adj)), ('not a move', P1, P2)
        checked += 1
        break
print('Lemma J2 walks verified:', checked)
