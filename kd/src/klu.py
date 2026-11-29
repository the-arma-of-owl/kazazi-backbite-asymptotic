"""Universal-anchor specialisation of the anchored Key Lemma (e not incident to b): b is named and known
adjacent to every named point.  These worlds hold in every universal-b model; certificates for them (Rot_b
allowed: CL is trivial when b is universal, consecutive cycle vertices are b-neighbours) would give the
anchored KL for e ∌ b in universal-b models, hence (induction from K_n, never deleting b-edges)
R_b(H + universal b) connected, i.e. Kazazi-deficient KD: R(H) connected for |H| odd, δ(H) ≥ (|H|-1)/2."""
import sys, pickle
from klgen import configs
from worldgen import world_from_pair
def ku_world(n, cfg, swap=False):
    m, j, c1, c2, P, Pp, X, Xp, hyps, uv, named = cfg
    if swap: X, Xp = Xp, X
    b = P[-1]
    def dirs(seq):
        pos = {v: i for i, v in enumerate(seq)}; d = {}
        for v in seq:
            dv = None
            if v + 1 <= n and abs(pos[v+1] - pos[v]) == 1 and frozenset((v, v+1)) != uv:
                dv = 1 if pos[v+1] == pos[v] + 1 else -1
            elif v - 1 >= 1 and abs(pos[v-1] - pos[v]) == 1 and frozenset((v, v-1)) != uv:
                dv = 1 if pos[v-1] == pos[v] - 1 else -1
            d[v] = dv if dv is not None else 1
        return d
    nm = set(named) | {b}
    extra = set(frozenset(h) for h in hyps)
    for i in range(1, n):
        if i == m: continue
        if i in nm and i+1 in nm: extra.add(frozenset((i, i+1)))
    for w in nm:
        if w != b and frozenset((w, b)) != uv: extra.add(frozenset((w, b)))
    dX, dXp = dirs(X), dirs(Xp)
    W, _ = world_from_pair([(v, dX[v]) for v in X], [(v, dXp[v]) for v in Xp], extraE=[tuple(e) for e in extra], N=[tuple(uv)], named_extra=nm)
    return W
def ku_worlds(nmax):
    out = {}
    for n in range(4, nmax+1):
        for cfg in configs(n):
            if cfg[0] >= n-1: continue          # e incident to b excluded
            W1 = ku_world(n, cfg); W2 = ku_world(n, cfg, swap=True)
            W = W1 if W1.key() <= W2.key() else W2
            out.setdefault(W.key(), (W, (n,) + cfg[:4]))
    return out
if __name__ == '__main__':
    from export_worlds import wline
    nmax = int(sys.argv[1])
    ws = sorted(ku_worlds(nmax).values(), key=lambda t: (t[0].r, t[0].key()))
    print('universal-anchor KL worlds (e ∌ b), n <=', nmax, ':', len(ws))
    open('../data/ku.txt', 'w').write(''.join(wline(W) + '\n' for W, c in ws))
    pickle.dump([c for W, c in ws], open('../data/ku_cfgs.pkl', 'wb'))
