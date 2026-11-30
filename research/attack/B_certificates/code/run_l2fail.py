import sys, time, anch
if len(sys.argv) > 4: anch.SI_MODE = sys.argv[4]
from worldgen import pure_worlds
from prover import Prover, tree_stats
ws = pure_worlds(2)
idxs = [int(x) for x in sys.argv[3].split(',')]
P = Prover(1, si=True, finite=12); P.allY = ('all' in sys.argv[2]); P.shiftY = ('shift' in sys.argv[2]); P.bestfirst = ('bf' in sys.argv[2])
dep = int(sys.argv[1]); t0 = time.time()
for i in idxs:
    d = None
    for dd in range(dep+1):
        d = P.prove(ws[i], dd)
        if d: break
    print(i, ws[i], '->', tree_stats(d) if d else None, '%.0fs' % (time.time()-t0), flush=True)
