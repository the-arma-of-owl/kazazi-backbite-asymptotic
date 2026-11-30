"""worldgen.py -- build anchored worlds from vertex-level data (pure worlds of level k).
Idea of pure worlds and of building worlds from concrete pairs: Estereg/math-results
(research-k3/REPORT.md Sec. 4.1, review2/REVIEW.md Lemma R1-R4).  Own implementation."""
import itertools
from anch import World, item, common_suffix_T0

def world_from_pair(X, Xp, extraE=(), N=(), named_extra=()):
    """X, Xp: lists of (vertex, dir) -- dir is the traversal direction relative to a fixed
    reference orientation (needed for the sign of 1-vertex segments).  Both must end with the same
    vertex (the anchor b).  Named vertices: endpoints of edges in the symmetric difference of the
    two paths, endpoints of extraE / N pairs, and named_extra.  Returns World."""
    import anch
    vx = [v for v, d in X]; vxp = [v for v, d in Xp]
    n = len(vx)
    assert sorted(vx) == sorted(vxp) and len(set(vx)) == n
    if anch.ANCHORED: assert vx[-1] == vxp[-1], 'not anchored'
    dX = {v: d for v, d in X}; dXp = {v: d for v, d in Xp}
    EX = {frozenset(e) for e in zip(vx, vx[1:])}
    EXp = {frozenset(e) for e in zip(vxp, vxp[1:])}
    named = set(named_extra)
    for e in EX ^ EXp: named |= set(e)
    for e in extraE: named |= set(e)
    for e in N: named |= set(e)
    items = []; cur = []
    for v in vx:
        if v in named:
            if cur: items.append(cur); cur = []
            items.append([v])
        else:
            cur.append(v)
    if cur: items.append(cur)
    kinds = ['P' if (len(it) == 1 and it[0] in named) else 'S' for it in items]
    pos = {}
    for i, it in enumerate(items):
        for t, v in enumerate(it): pos[v] = (i, t)
    xp = []; t = 0
    while t < n:
        v = vxp[t]; i, k = pos[v]; it = items[i]
        if kinds[i] == 'P':
            xp.append(i); t += 1; continue
        L = len(it)
        if vxp[t:t+L] == it: sgn = 1
        elif vxp[t:t+L] == it[::-1]: sgn = -1
        else: raise ValueError('segment not contiguous in Xp')
        rel = {dXp[w] * dX[w] for w in it}
        assert len(rel) == 1, 'inconsistent directions'
        rel = rel.pop()
        if L >= 2: assert rel == sgn, 'direction mismatch'
        xp.append(i if rel == 1 else ~i)
        t += L
    vid = {it[0]: i for i, it in enumerate(items) if kinds[i] == 'P'}
    E = set()
    for e in extraE:
        a, b = tuple(e); E.add(tuple(sorted((vid[a], vid[b]))))
    NN = set()
    for e in N:
        a, b = tuple(e); NN.add(tuple(sorted((vid[a], vid[b]))))
    return World(kinds, xp, E, NN), items

def canonical_sym(X, Xp, extraE=(), N=(), named_extra=()):
    """canonical world up to the symmetry X <-> X'"""
    W1, _ = world_from_pair(X, Xp, extraE, N, named_extra)
    W2, _ = world_from_pair(Xp, X, extraE, N, named_extra)
    return W1 if W1.key() <= W2.key() else W2

def with_T0(W):
    T0 = common_suffix_T0(W.kinds, W.xp)
    # exactness of the root common suffix: the items preceding T0 in X and X' must be distinct
    r = W.r; t = len(T0)
    if t < r:
        assert item(W.xp[r-t-1]) != r-t-1, 'root suffix not exact'
    return World(W.kinds, W.xp, W.E, W.N, T0)

def pure_worlds(k, maxlen=4, sym=True, T0=True):
    """all anchored pure worlds of level k: X = (B1..B_{k+1}), X' = signed perm of B1..Bk then
    B_{k+1} forward, every junction of X broken (edge distance exactly k)."""
    out = {}
    for lens in itertools.product(range(1, maxlen+1), repeat=k+1):
        blocks = []; v = 0
        for L in lens:
            blocks.append(list(range(v, v+L))); v += L
        X = [(w, 1) for B in blocks for w in B]
        Xedges = {frozenset(e) for e in zip([w for w, _ in X], [w for w, _ in X][1:])}
        for perm in itertools.permutations(range(k)):
            for signs in itertools.product((1, -1), repeat=k):
                if any(signs[t] == -1 and lens[perm[t]] == 1 for t in range(k)): continue
                Xp = []
                for t in range(k):
                    B = blocks[perm[t]]
                    Xp += [(w, signs[t]) for w in (B if signs[t] == 1 else B[::-1])]
                Xp += [(w, 1) for w in blocks[k]]
                vxp = [w for w, _ in Xp]
                Xpedges = {frozenset(e) for e in zip(vxp, vxp[1:])}
                if len(Xedges - Xpedges) != k: continue
                W = canonical_sym(X, Xp) if sym else world_from_pair(X, Xp)[0]
                if T0: W = with_T0(W)
                out.setdefault(W.key(), W)
    return list(out.values())

if __name__ == '__main__':
    import sys
    for k in (1, 2, 3):
        ws = pure_worlds(k)
        print('level', k, 'pure anchored worlds:', len(ws))
        if k <= 2:
            for W in ws: print('  ', W)

def pure_worlds_unanch(k, maxlen=4):
    """unanchored pure worlds of level k (control): X' any signed perm of the k+1 blocks breaking all
    junctions; canonical up to reversal of X, reversal of X', and X<->X'."""
    import anch
    assert not anch.ANCHORED
    out = {}
    for lens in itertools.product(range(1, maxlen+1), repeat=k+1):
        blocks = []; v = 0
        for L in lens:
            blocks.append(list(range(v, v+L))); v += L
        X = [(w, 1) for B in blocks for w in B]
        vx = [w for w, _ in X]
        Xedges = {frozenset(e) for e in zip(vx, vx[1:])}
        for perm in itertools.permutations(range(k+1)):
            for signs in itertools.product((1, -1), repeat=k+1):
                if any(signs[t] == -1 and lens[perm[t]] == 1 for t in range(k+1)): continue
                Xp = []
                for t in range(k+1):
                    B = blocks[perm[t]]
                    Xp += [(w, signs[t]) for w in (B if signs[t] == 1 else B[::-1])]
                vxp = [w for w, _ in Xp]
                Xpedges = {frozenset(e) for e in zip(vxp, vxp[1:])}
                if len(Xedges - Xpedges) != k: continue
                cands = []
                Xr = [(w, -d) for w, d in reversed(X)]; Xpr = [(w, -d) for w, d in reversed(Xp)]
                for A, B in ((X, Xp), (X, Xpr), (Xr, Xp), (Xr, Xpr), (Xp, X), (Xpr, X), (Xp, Xr), (Xpr, Xr)):
                    W, _ = world_from_pair(A, B)
                    xpc = anch.canon_unanch(W.kinds, W.xp)
                    W = World(W.kinds, xpc, W.E, W.N)
                    cands.append(W)
                W = min(cands, key=lambda w: w.key())
                out.setdefault(W.key(), W)
    return list(out.values())
