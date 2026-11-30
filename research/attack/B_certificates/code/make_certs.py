"""prove all pure worlds of a level and write certificates (JSON) for verify_cert.py"""
import sys, time, json, anch
from worldgen import pure_worlds
from prover import Prover, tree_stats, to_json
level = int(sys.argv[1]); maxdepth = int(sys.argv[2]); out = sys.argv[3]
only = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 and sys.argv[4] else None
anch.SI_MODE = 'si'
ws = pure_worlds(level)
P = Prover(level - 1, si=True, finite=12); P.shiftY = True
roots = []; stats = {}; t0 = time.time(); fails = []
for i, W in enumerate(ws):
    if only is not None and i not in only: continue
    d = None
    for dd in range(maxdepth + 1):
        d = P.prove(W, dd)
        if d: break
    k = tree_stats(d)['depth'] if d else 'fail'
    stats[k] = stats.get(k, 0) + 1
    wj = [''.join(W.kinds), list(W.xp), [list(e) for e in sorted(W.E)], [list(e) for e in sorted(W.N)], sorted(W.T0)]
    if d: roots.append({'idx': i, 'world': wj, 'cert': to_json(d)})
    else: fails.append(i)
    print(i, k, '%.0fs' % (time.time() - t0), flush=True)
json.dump({'level': level, 'step_k': level - 1, 'si': 'si', 'roots': roots, 'fails': fails}, open(out, 'w'))
print('FINAL', stats, 'fails', fails, '%.0fs' % (time.time() - t0))
