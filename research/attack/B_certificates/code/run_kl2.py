import sys, time, pickle
from klgen import all_kl_worlds
from prover import Prover, tree_stats
from anch import World
lev = int(sys.argv[1]); maxdepth = int(sys.argv[2]); fin = int(sys.argv[3])
fails = pickle.load(open(sys.argv[4], 'rb'))
P = Prover(lev, finite=fin)
t0 = time.time(); stats = {}; still = []
for i, (key, cfg) in enumerate(fails):
    kinds, xp, E, N, T0 = key
    W = World(kinds, xp, E, N, T0)
    d = None
    for dep in range(0, maxdepth+1):
        d = P.prove(W, dep)
        if d is not None: break
    if d is None: still.append((key, cfg)); stats['fail'] = stats.get('fail', 0) + 1
    else:
        st = tree_stats(d); stats[st['depth']] = stats.get(st['depth'], 0) + 1
    if i % 20 == 0: print(i, stats, '%.0fs' % (time.time()-t0), flush=True)
print('FINAL', stats, '%.0fs' % (time.time()-t0))
pickle.dump(still, open(sys.argv[5], 'wb'))
