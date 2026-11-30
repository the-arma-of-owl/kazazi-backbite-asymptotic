"""anchored KL worlds with e incident to b (m = n-1): enough to delete the edges at b."""
import sys, time, pickle
from klgen import configs, kl_world, kl_world_swapped
def klb_worlds(nmax=16):
    out = {}
    for n in range(3, nmax+1):
        for cfg in configs(n):
            m = cfg[0]
            if m != n-1: continue
            W = kl_world(n, cfg); W2 = kl_world_swapped(n, cfg)
            if W2.key() < W.key(): W = W2
            out.setdefault(W.key(), (W, (n,) + cfg[:4]))
    return out
if __name__ == '__main__':
    for N in range(5, 17):
        print(N, len(klb_worlds(N)), flush=True)
