import sys, time
import anch
anch.ANCHORED = False
from worldgen import pure_worlds_unanch
from prover import Prover, tree_stats
ws = pure_worlds_unanch(int(sys.argv[1]))
print('unanchored pure worlds level', sys.argv[1], ':', len(ws))
P = Prover(int(sys.argv[1]) - 1)
stats = {}; t0 = time.time()
for i, W in enumerate(ws):
    d = None
    for dd in range(int(sys.argv[2]) + 1):
        d = P.prove(W, dd)
        if d: break
    k = tree_stats(d)['depth'] if d else 'fail'
    stats[k] = stats.get(k, 0) + 1
    if d is None: print('FAIL', W, flush=True)
print('stats', stats, '%.0fs' % (time.time() - t0))
