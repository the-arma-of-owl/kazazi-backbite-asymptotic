"""Refined exit scheme for KL_b (PROVED in REPORT §2b'): if P has an anchored exit E_c with c >= j, then
E_c(P') exists and E_c(P) -> E_c(P') is ONE front backbite (target p_j); and P has an exit >= j iff P' has one.
So K1 is needed only for exit pairs with 1 <= c1 <= j-1 and 1 <= c2 <= j-1 (c2 indexed in P')."""
import sys, pickle
from klgen import configs, kl_world, kl_world_swapped
def needed2(cfg):
    m, j, c1, c2 = cfg[:4]
    if j == 2:
        return (c1 >= 1 and c2 >= 1) or (max(c1, c2) >= 1 and min(c1, c2) == 0)
    return 1 <= c1 <= j-1 and 1 <= c2 <= j-1
if __name__ == '__main__':
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    allw = {}; need = set()
    for n in range(3, nmax+1):
        for cfg in configs(n):
            if cfg[0] != n-1: continue
            W = kl_world(n, cfg); W2 = kl_world_swapped(n, cfg)
            if W2.key() < W.key(): W = W2
            allw.setdefault(W.key(), (W, (n,) + cfg[:4]))
            if needed2(cfg): need.add(W.key())
    print('KL_b worlds', len(allw), 'needed under refined scheme', len(need))
    pickle.dump(need, open('../data/klb_needed2_keys.pkl', 'wb'))
