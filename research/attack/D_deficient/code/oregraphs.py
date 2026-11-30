"""random Ore graphs (sigma_2 >= threshold) with vertices of small degree; adjacency as int bitmasks"""
import random
def deg(adj, x): return bin(adj[x]).count('1')
def sigma2_ok(adj, verts, thr, skip=()):
    vs = list(verts)
    for i, x in enumerate(vs):
        for y in vs[i+1:]:
            if not (adj[x] >> y) & 1 and deg(adj, x) + deg(adj, y) < thr: return False
    return True
def violating(adj, verts, thr):
    vs = list(verts); out = []
    for i, x in enumerate(vs):
        for y in vs[i+1:]:
            if not (adj[x] >> y) & 1 and deg(adj, x) + deg(adj, y) < thr: out.append((x, y))
    return out
def repair(adj, verts, thr, rng, small=(), forbid=frozenset()):
    """add edges until sigma_2 >= thr on verts; prefer not to raise the degree of `small` vertices;
    never add a pair in forbid (set of frozensets)"""
    verts = list(verts)
    for _ in range(20 * len(verts) ** 2):
        bad = violating(adj, verts, thr)
        if not bad: return True
        x, y = rng.choice(bad)
        # raise the degree of the endpoint that is not small (or the larger one)
        cands = [z for z in (x, y) if z not in small] or [x, y]
        z = max(cands, key=lambda t: deg(adj, t)) if rng.random() < 0.7 else rng.choice(cands)
        nb = [w for w in verts if w != z and not (adj[z] >> w) & 1 and frozenset((z, w)) not in forbid and w not in small]
        if not nb: nb = [w for w in verts if w != z and not (adj[z] >> w) & 1 and frozenset((z, w)) not in forbid]
        if not nb: return False
        w = rng.choice(nb); adj[z] |= 1 << w; adj[w] |= 1 << z
    return not violating(adj, verts, thr)
def prune(adj, verts, thr, rng, keep=frozenset()):
    E = [(x, y) for x in verts for y in verts if x < y and (adj[x] >> y) & 1 and frozenset((x, y)) not in keep]
    rng.shuffle(E)
    for x, y in E:
        adj[x] &= ~(1 << y); adj[y] &= ~(1 << x)
        if not sigma2_ok(adj, verts, thr):
            adj[x] |= 1 << y; adj[y] |= 1 << x
    return adj
def rand_ore_H(m, rng):
    """H on vertices 0..m-1 with sigma_2(H) >= m-1, edge-minimal, usually with a vertex of small degree"""
    p = rng.uniform(0.15, 0.6); adj = [0] * m
    for x in range(m):
        for y in range(x + 1, m):
            if rng.random() < p: adj[x] |= 1 << y; adj[y] |= 1 << x
    small = set(rng.sample(range(m), rng.choice([0, 1, 1, 2])))
    for z in small:   # make z sparse
        for w in range(m):
            if w != z and rng.random() < 0.7: adj[z] &= ~(1 << w); adj[w] &= ~(1 << z)
    if not repair(adj, range(m), m - 1, rng, small): return None
    prune(adj, range(m), m - 1, rng)
    return adj
