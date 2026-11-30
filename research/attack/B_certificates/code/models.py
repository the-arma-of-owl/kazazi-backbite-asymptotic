"""models.py -- random concrete models of a world: segment lengths, random Dirac completion,
optional edge-minimisation (keep delta >= n/2, required edges, required non-edges)."""
import random
from anch import item

def instantiate(W, lens):
    """lens: dict segment item -> length.  returns (n, Xv, Xpv, req_edges, nonedges)"""
    verts = {}; v = 0
    for i, k in enumerate(W.kinds):
        L = 1 if k == 'P' else lens[i]
        verts[i] = list(range(v, v+L)); v += L
    n = v
    Xv = [x for i in range(W.r) for x in verts[i]]
    Xpv = []
    for s in W.xp:
        i = item(s); Xpv += verts[i] if s >= 0 else verts[i][::-1]
    req = set()
    for seq in (Xv, Xpv):
        for a, b in zip(seq, seq[1:]): req.add(frozenset((a, b)))
    for a, b in W.E: req.add(frozenset((verts[a][0], verts[b][0])))
    non = {frozenset((verts[a][0], verts[b][0])) for a, b in W.N}
    return n, Xv, Xpv, req, non

def random_model(W, lens, rng, minimise=True, extra_p=0.0):
    n, Xv, Xpv, req, non = instantiate(W, lens)
    if req & non: return None
    adj = [set() for _ in range(n)]
    for e in req:
        a, b = tuple(e); adj[a].add(b); adj[b].add(a)
    need = (n + 1) // 2
    pairs = [frozenset((a, b)) for a in range(n) for b in range(a+1, n)]
    free = [e for e in pairs if e not in req and e not in non]
    rng.shuffle(free)
    # add edges preferring low-degree vertices
    for e in free:
        a, b = tuple(e)
        if (len(adj[a]) < need or len(adj[b]) < need) or rng.random() < extra_p:
            adj[a].add(b); adj[b].add(a)
    if min(len(s) for s in adj) < need: return None
    if minimise:
        cand = [e for e in pairs if e not in req]
        rng.shuffle(cand)
        for e in cand:
            a, b = tuple(e)
            if b in adj[a] and len(adj[a]) > need and len(adj[b]) > need:
                adj[a].discard(b); adj[b].discard(a)
    return n, adj, Xv, Xpv

def fmt_model(m):
    n, adj, Xv, Xpv = m
    masks = [sum(1 << j for j in adj[i]) for i in range(n)]
    return ' '.join(map(str, [n] + masks + Xv + Xpv))
