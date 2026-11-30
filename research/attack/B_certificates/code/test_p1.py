import sys, time, anch
from anch import World
from prover import Prover, tree_stats
anch.SI_MODE = 'si'
P = Prover(1, si=True, finite=12); P.shiftY = True; P.bestfirst = True; P.bf_maxfail = int(sys.argv[2])
# P1: 2-opt, U=(s,u), M=(m1,S,m2), b
W1 = World(['P','P','P','S','P','P'], (0,1,4,~3,2,5), {(0,1),(1,2),(1,4),(2,5),(4,5)}, set(), {5})
# P1': U=(s,S0,u)
W2 = World(['P','S','P','P','S','P','P'], (0,1,2,5,~4,3,6), {(2,3),(2,5),(3,6),(5,6)}, set(), {6})
t0 = time.time()
for W in (W1, W2):
    d = None
    for dd in range(int(sys.argv[1]) + 1):
        d = P.prove(W, dd)
        if d: break
    print(W, '->', tree_stats(d) if d else None, '%.0fs' % (time.time() - t0), P.stats, flush=True)
