import sys, time, pickle
from klgen import all_kl_worlds
from prover import Prover, tree_stats
lev = int(sys.argv[1]); maxdepth = int(sys.argv[2]); nmax = int(sys.argv[3]) if len(sys.argv) > 3 else 14
ws = all_kl_worlds(nmax)
items = sorted(ws.values(), key=lambda t: (t[0].r, t[0].key()))
fin = int(sys.argv[4]) if len(sys.argv) > 4 else 0
P = Prover(lev, finite=fin)
t0 = time.time(); fails = []; stats = {}
for i, (W, cfg) in enumerate(items):
    d = None
    for dep in range(0, maxdepth+1):
        d = P.prove(W, dep)
        if d is not None: break
    if d is None:
        fails.append((W, cfg)); stats['fail'] = stats.get('fail', 0) + 1
    else:
        st = tree_stats(d); stats[st['depth']] = stats.get(st['depth'], 0) + 1
    if i % 100 == 0: print(i, stats, '%.0fs' % (time.time()-t0), flush=True)
print('FINAL', stats, '%.0fs' % (time.time()-t0))
pickle.dump([(W.key(), cfg) for W, cfg in fails], open('../data/kl_fails_L%d_d%d.pkl' % (lev, maxdepth), 'wb'))
for W, cfg in fails[:30]: print('FAIL', cfg, W)
