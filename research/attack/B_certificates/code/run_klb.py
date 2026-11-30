import sys, time, pickle, anch
from klb import klb_worlds
from prover import Prover, tree_stats
maxdepth = int(sys.argv[1]); mode = sys.argv[2]
ws = sorted(klb_worlds(16).values(), key=lambda t: (t[0].r, t[0].key()))
P = Prover(1, finite=12); P.shiftY = ('shift' in mode); P.allY = ('all' in mode); P.bestfirst = ('bf' in mode)
stats = {}; fails = []; t0 = time.time(); proofs = {}
for i, (W, cfg) in enumerate(ws):
    d = None
    for dd in range(maxdepth + 1):
        d = P.prove(W, dd)
        if d: break
    k = tree_stats(d)['depth'] if d else 'fail'
    stats[k] = stats.get(k, 0) + 1
    if d is None: fails.append((W.key(), cfg))
    else: proofs[W.key()] = d
    if i % 25 == 0: print(i, stats, '%.0fs' % (time.time() - t0), flush=True)
print('FINAL', stats, '%.0fs' % (time.time() - t0), flush=True)
pickle.dump(fails, open('../data/klb_fails_d%d_%s.pkl' % (maxdepth, mode), 'wb'))
for k, cfg in fails[:40]: print('FAIL', cfg, anch.World(*k))
