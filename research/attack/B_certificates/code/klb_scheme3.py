"""Canonical-exit scheme for KL_b: S(P) = {E_{c*}(P)}, c* = the LARGEST anchored exit index >= 1 (exists by
counting).  Needed: K1 (j >= 3): 1 <= c1, c2 <= j-1 (if P has an exit >= j, c*(P) = c*(P') >= j and the two
canonical exits are one front backbite apart); K0 (j = 2): {c1, c2} = {0, c}, c >= 1.  K2 is void."""
import sys, pickle
from klgen import configs, kl_world, kl_world_swapped
def needed3(cfg):
    m, j, c1, c2 = cfg[:4]
    if j == 2:
        return max(c1, c2) >= 1 and min(c1, c2) == 0
    return 1 <= c1 <= j-1 and 1 <= c2 <= j-1
if __name__ == '__main__':
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    allw = {}; need = set(); cfgs_of = {}
    for n in range(3, nmax+1):
        for cfg in configs(n):
            if cfg[0] != n-1: continue
            W = kl_world(n, cfg); W2 = kl_world_swapped(n, cfg)
            if W2.key() < W.key(): W = W2
            allw.setdefault(W.key(), (W, (n,) + cfg[:4]))
            if needed3(cfg): need.add(W.key())
    print('KL_b worlds', len(allw), 'needed under canonical-max scheme', len(need))
    pickle.dump(need, open('../data/klb_needed3_keys.pkl', 'wb'))
