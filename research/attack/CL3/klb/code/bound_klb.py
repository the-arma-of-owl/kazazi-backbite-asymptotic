"""Completeness of the needed KL_b world list for all n.
(1) max number of named vertices over needed configurations (m = n-1), n <= NM;
(2) needed world set for n <= NB, compared with the 156 keys from B."""
import sys, pickle, time
from klgen import configs, kl_world, kl_world_swapped
from klb_scheme3 import needed3
from worldgen import world_from_pair
NB = int(sys.argv[1])
need156 = pickle.load(open('../data/klb_needed3_keys.pkl', 'rb'))
seen = set(); first_n = {}; maxnamed = 0; maxitems = 0; t0 = time.time()
for n in range(3, NB+1):
    cnt = 0
    for cfg in configs(n):
        if cfg[0] != n-1 or not needed3(cfg): continue
        W = kl_world(n, cfg); W2 = kl_world_swapped(n, cfg)
        if W2.key() < W.key(): W = W2
        k = W.key()
        npts = sum(1 for x in W.kinds if x == 'P')
        maxnamed = max(maxnamed, npts); maxitems = max(maxitems, len(W.kinds))
        if k not in seen: seen.add(k); first_n[k] = n
        cnt += 1
    print('n=%d needed configs=%d distinct needed worlds so far=%d (max points %d, max items %d) %.1fs' % (n, cnt, len(seen), maxnamed, maxitems, time.time()-t0)); sys.stdout.flush()
print('equal to the 156 list:', seen == set(need156), 'extra:', len(seen - set(need156)), 'missing:', len(set(need156) - seen))
