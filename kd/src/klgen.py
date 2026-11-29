"""klgen.py -- anchored Key-Lemma worlds.
Configuration (Estereg, PROOF.md Sec. 2-5, review2 Sec. 1a), anchored version: P=(p_1..p_n) in P_e,
b = p_n fixed; e = p_m p_{m+1}; front move to P'=(p_{j-1}..p_1,p_j..p_n), j != m+1, p_1~p_j;
c1 an anchored exit index of P (0<=c1<=n-1, c1 != m), c2 an anchored exit index of P'.
X = E_{c1}(P), X' = E_{c2}(P').  Own implementation."""
import itertools
from worldgen import world_from_pair
from anch import World

def exit_conditions(seq, m, c):
    """seq: list of vertices (front..back), e at positions m,m+1 (1-based) with x=seq[m-1],
    y=seq[m].  Returns (list of required adjacent pairs, exit path as list) or None if c is
    not allowed (anchored: c <= n-1)."""
    n = len(seq)
    x, y = seq[m-1], seq[m]
    p = lambda i: seq[i-1]
    if c == m or c < 0 or c > n-1: return None
    if c < m:
        req = [(y, p(c+1))]
        if c >= 1: req.append((x, p(c)))
        path = [p(i) for i in range(1, c+1)] + [p(i) for i in range(m, c, -1)] + [p(i) for i in range(m+1, n+1)]
    else:
        req = [(x, p(c)), (y, p(c+1))]
        path = [p(i) for i in range(1, m+1)] + [p(i) for i in range(c, m, -1)] + [p(i) for i in range(c+1, n+1)]
    return req, path

def configs(n):
    """yield (m, j, c1, c2, X, Xp, hyps, N, named) for all possible anchored configurations"""
    P = list(range(1, n+1))
    for m in range(1, n):
        u, v = P[m-1], P[m]
        uv = frozenset((u, v))
        for j in range(2, n+1):
            if j == m+1: continue
            if j == 2 and m == 1: continue   # p1p2 = e is not an F-edge
            H1 = (P[0], P[j-1])
            Pp = P[:j-1][::-1] + P[j-1:]
            if j <= m: mp = m
            else: mp = j - m - 1
            assert frozenset((Pp[mp-1], Pp[mp])) == uv
            for c1 in range(0, n):
                r1 = exit_conditions(P, m, c1)
                if r1 is None: continue
                req1, X = r1
                for c2 in range(0, n):
                    r2 = exit_conditions(Pp, mp, c2)
                    if r2 is None: continue
                    req2, Xp = r2
                    hyps = [H1] + req1 + req2
                    bad = False
                    for a, b in hyps:
                        if a == b or frozenset((a, b)) == uv: bad = True; break
                    if bad: continue
                    named = {u, v, P[0], P[j-1]}
                    for a, b in hyps: named.add(a); named.add(b)
                    yield (m, j, c1, c2, P, Pp, X, Xp, hyps, uv, named)

def kl_world(n, cfg):
    m, j, c1, c2, P, Pp, X, Xp, hyps, uv, named = cfg
    # directions relative to P: compute by tracking each vertex's traversal direction.
    # In X and Xp, a vertex's direction = direction of its block; we derive it from neighbours.
    def dirs(seq):
        pos = {v: i for i, v in enumerate(seq)}
        d = {}
        for v in seq:
            # direction: +1 if the P-successor of v (if in same run) follows v in seq
            # use any P-neighbour which is adjacent in seq as well
            dv = None
            if v + 1 <= n and abs(pos[v+1] - pos[v]) == 1 and frozenset((v, v+1)) != uv:
                dv = 1 if pos[v+1] == pos[v] + 1 else -1
            elif v - 1 >= 1 and abs(pos[v-1] - pos[v]) == 1 and frozenset((v, v-1)) != uv:
                dv = 1 if pos[v-1] == pos[v] - 1 else -1
            d[v] = dv if dv is not None else 1
        return d
    dX = dirs(X); dXp = dirs(Xp)
    # P-edges between named vertices (H0), except e
    extra = set()
    for a, b in hyps: extra.add(frozenset((a, b)))
    for i in range(1, n):
        if i == m: continue
        if i in named and i+1 in named: extra.add(frozenset((i, i+1)))
    W, items = world_from_pair([(v, dX[v]) for v in X], [(v, dXp[v]) for v in Xp],
                               extraE=[tuple(e) for e in extra], N=[tuple(uv)], named_extra=named)
    return W

def all_kl_worlds(nmax=17, sym=True):
    out = {}
    for n in range(3, nmax+1):
        for cfg in configs(n):
            try:
                W = kl_world(n, cfg)
            except AssertionError as ex:
                raise
            if sym:
                # symmetric claim: canonical up to X<->X'
                m, j, c1, c2, P, Pp, X, Xp, hyps, uv, named = cfg
                W2 = kl_world_swapped(n, cfg)
                if W2.key() < W.key(): W = W2
            out.setdefault(W.key(), (W, (n,) + cfg[:4]))
    return out

def kl_world_swapped(n, cfg):
    m, j, c1, c2, P, Pp, X, Xp, hyps, uv, named = cfg
    cfg2 = (m, j, c1, c2, P, Pp, Xp, X, hyps, uv, named)
    return kl_world(n, cfg2)

if __name__ == '__main__':
    import sys
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    prev = None
    for N in range(5, nmax+1):
        ws = all_kl_worlds(N)
        print('n<=%d: %d distinct anchored KL worlds' % (N, len(ws)), flush=True)
