import sys
from anch import *
from worldgen import pure_worlds
from prover import Prover
from diag import best_splits

def explore(P, W, depth, indent=''):
    print(indent + 'WORLD', W)
    if depth == 0: return
    bs = best_splits(P, W, 1)
    if not bs: print(indent + '  (no nonvacuous split)'); return
    nf, nc, (Y, c, cp), fails = bs[0]
    print(indent + '  best split Y=%s c=%s cp=%s : %d/%d fail' % (fmt_seq(W.kinds, Y), c, cp, nf, nc))
    for f in fails[:4]:
        explore(P, f, depth-1, indent + '    ')

if __name__ == '__main__':
    level = int(sys.argv[1]); idx = int(sys.argv[2]); depth = int(sys.argv[3])
    W = pure_worlds(level)[idx]
    P = Prover(level-1, si=True)
    explore(P, W, depth)
