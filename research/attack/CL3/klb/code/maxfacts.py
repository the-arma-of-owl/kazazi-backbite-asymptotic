"""Exit-maximality clauses for KL_b worlds under the canonical scheme (c* = largest anchored exit >= 1).
For a needed configuration (n, m=n-1, j, c1, c2): P has no exit at c in (c1, n-3], P' none in (c2, n-3].
No exit at c means NOT(u ~ p_c AND b ~ p_{c+1}), u = p_{n-1}, b = p_n.
We translate each clause to world ports (point i -> (i,0); segment i -> (i,0) first / (i,1) last, X-direction)
when both p_c and p_{c+1} are ports, and intersect over all configurations (n <= NMAX) giving the same world."""
import sys, pickle
from klgen import configs, exit_conditions
from klb_scheme3 import needed3
from worldgen import world_from_pair
import anch

def dirs(seq, n, uv):
    pos = {v: i for i, v in enumerate(seq)}
    d = {}
    for v in seq:
        dv = None
        if v + 1 <= n and abs(pos[v+1] - pos[v]) == 1 and frozenset((v, v+1)) != uv:
            dv = 1 if pos[v+1] == pos[v] + 1 else -1
        elif v - 1 >= 1 and abs(pos[v-1] - pos[v]) == 1 and frozenset((v, v-1)) != uv:
            dv = 1 if pos[v-1] == pos[v] - 1 else -1
        d[v] = dv if dv is not None else 1
    return d

def world_and_items(n, cfg, swap):
    m, j, c1, c2, P, Pp, X, Xp, hyps, uv, named = cfg
    if swap: X, Xp = Xp, X
    dX = dirs(X, n, uv); dXp = dirs(Xp, n, uv)
    extra = set(frozenset(e) for e in hyps)
    for i in range(1, n):
        if i == m: continue
        if i in named and i+1 in named: extra.add(frozenset((i, i+1)))
    W, items = world_from_pair([(v, dX[v]) for v in X], [(v, dXp[v]) for v in Xp],
                               extraE=[tuple(e) for e in extra], N=[tuple(uv)], named_extra=named)
    return W, items

def port_map(W, items):
    pm = {}
    for i, it in enumerate(items):
        if W.kinds[i] == 'P': pm[it[0]] = (i, 0)
        else:
            pm[it[0]] = (i, 0); pm[it[-1]] = (i, 1) if len(it) > 1 else (i, 0)
            if len(it) == 1: pm[it[0]] = ('S1', i)   # length-1 segment: both ends; mark specially
    return pm

def clauses(n, cfg, W, items):
    m, j, c1, c2, P, Pp, X, Xp, hyps, uv, named = cfg
    u, b = P[n-2], P[n-1]
    pm = port_map(W, items)
    out = set(); skipped = 0
    for seq, cc in ((P, c1), (Pp, c2)):
        for c in range(cc+1, n-2):    # c in (cc, n-3]
            pc, pc1 = seq[c-1], seq[c]
            if pc not in pm or pc1 not in pm: skipped += 1; continue
            a, bb = pm[pc], pm[pc1]
            if isinstance(a, tuple) and a[0] == 'S1' or isinstance(bb, tuple) and bb[0] == 'S1':
                skipped += 1; continue
            out.add((tuple(sorted((pm[u], a))), tuple(sorted((pm[b], bb)))))
    return out, skipped

if __name__ == '__main__':
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    need = pickle.load(open('../data/klb_needed3_keys.pkl', 'rb'))
    per = {}
    for n in range(3, NMAX+1):
        for cfg in configs(n):
            if cfg[0] != n-1 or not needed3(cfg): continue
            W1, it1 = world_and_items(n, cfg, False); W2, it2 = world_and_items(n, cfg, True)
            W, it = (W2, it2) if W2.key() < W1.key() else (W1, it1)
            assert W.key() in need
            cl, sk = clauses(n, cfg, W, it)
            per.setdefault(W.key(), []).append((n, cfg[:4], cl))
    pickle.dump(per, open('../data/maxclauses_n%d.pkl' % NMAX, 'wb'))
    print('worlds with needed configs:', len(per))
