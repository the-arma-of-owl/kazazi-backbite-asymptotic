import sys, time, pickle, anch
from worldgen import pure_worlds
from prover import Prover, tree_stats
level = int(sys.argv[1]); maxdepth = int(sys.argv[2]); mode = sys.argv[3]
anch.SI_MODE = 'si'
ws = pure_worlds(level)
print('level', level, 'worlds', len(ws), flush=True)
P = Prover(level - 1, si=('si' in mode), finite=12); P.shiftY = ('shift' in mode); P.allY = ('all' in mode)
stats = {}; fails = []; t0 = time.time()
for i, W in enumerate(ws):
    d = None
    for dd in range(maxdepth + 1):
        d = P.prove(W, dd)
        if d: break
    k = tree_stats(d)['depth'] if d else 'fail'
    stats[k] = stats.get(k, 0) + 1
    if d is None: fails.append(W.key())
    if i % 25 == 0: print(i, stats, '%.0fs' % (time.time() - t0), flush=True)
print('FINAL', stats, '%.0fs' % (time.time() - t0), flush=True)
pickle.dump(fails, open('../data/fails_L%d_d%d_%s.pkl' % (level, maxdepth, mode), 'wb'))
for k in fails[:40]:
    print('FAIL', anch.World(*k))
