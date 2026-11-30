"""Which KL_b worlds are needed under the exit scheme S(P) = {anchored exits E_c(P) with c >= 1}
(always nonempty when e = ub, by counting).  Needed configurations:
  (K2') j = 2, c1, c2 >= 1;  (K1') j >= 3, c1, c2 >= 1;  (K0') j = 2, one of c1, c2 = 0, the other >= 1."""
import sys, pickle
from klgen import configs, kl_world, kl_world_swapped
def needed(cfg):
    m, j, c1, c2 = cfg[:4]
    if c1 >= 1 and c2 >= 1: return True
    if j == 2 and max(c1, c2) >= 1 and min(c1, c2) == 0: return True
    return False
def scheme_worlds(nmax=17):
    allw = {}; need = set()
    for n in range(3, nmax+1):
        for cfg in configs(n):
            if cfg[0] != n-1: continue
            W = kl_world(n, cfg); W2 = kl_world_swapped(n, cfg)
            if W2.key() < W.key(): W = W2
            allw.setdefault(W.key(), (W, (n,) + cfg[:4]))
            if needed(cfg): need.add(W.key())
    return allw, need
if __name__ == '__main__':
    allw, need = scheme_worlds(int(sys.argv[1]) if len(sys.argv) > 1 else 13)
    print('KL_b worlds', len(allw), 'needed under scheme', len(need))
    pickle.dump(need, open('../data/klb_needed_keys.pkl', 'wb'))
