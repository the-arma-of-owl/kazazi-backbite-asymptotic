import sys, time, pickle, anch, json
from klgen import all_kl_worlds
from prover import Prover, tree_stats, to_json
maxdepth = int(sys.argv[1]); mode = sys.argv[2]; nmax = int(sys.argv[3]); out = sys.argv[4]
part = int(sys.argv[5]) if len(sys.argv) > 5 else 0; nparts = int(sys.argv[6]) if len(sys.argv) > 6 else 1
ws = sorted(all_kl_worlds(nmax).values(), key=lambda t: (t[0].r, t[0].key()))
ws = ws[part::nparts]
P = Prover(1, finite=12); P.shiftY = ('shift' in mode); P.allY = ('all' in mode); P.bestfirst = ('bf' in mode)
stats = {}; fails = []; t0 = time.time(); roots = []
for i, (W, cfg) in enumerate(ws):
    d = None
    for dd in range(maxdepth + 1):
        d = P.prove(W, dd)
        if d: break
    k = tree_stats(d)['depth'] if d else 'fail'
    stats[k] = stats.get(k, 0) + 1
    wj = [''.join(W.kinds), list(W.xp), [list(e) for e in sorted(W.E)], [list(e) for e in sorted(W.N)], sorted(W.T0)]
    if d is None: fails.append({'world': wj, 'cfg': list(cfg)})
    else: roots.append({'world': wj, 'cfg': list(cfg), 'cert': to_json(d)})
    if i % 25 == 0: print(i, len(ws), stats, '%.0fs' % (time.time() - t0), flush=True)
print('FINAL', stats, '%.0fs' % (time.time() - t0), flush=True)
json.dump({'step_k': 1, 'roots': roots, 'fails': fails}, open(out, 'w'))
