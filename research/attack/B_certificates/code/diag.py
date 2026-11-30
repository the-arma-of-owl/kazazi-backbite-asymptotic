import sys, time
from anch import *
from worldgen import pure_worlds
from prover import Prover

def best_splits(P, W, top=5):
    arrs, comp, chain = P.leaf(W)
    res = []
    for (Y, c, cp) in P.candidates(W, arrs, comp):
        ch = split_children(W, Y, c, cp)
        if any(x.key() == W.key() for x in ch): continue
        fails = [x for x in ch if P.leaf(x)[2] is None]
        res.append((len(fails), len(ch), (Y, c, cp), fails))
    res.sort(key=lambda t: (t[0], t[1]))
    return res[:top]

if __name__ == '__main__':
    level = int(sys.argv[1]); idx = int(sys.argv[2])
    ws = pure_worlds(level)
    W = ws[idx]
    P = Prover(level-1, si=True)
    print('WORLD', W)
    for nf, nc, (Y, c, cp), fails in best_splits(P, W, 4):
        print('split Y=%s c=%s cp=%s : %d/%d children fail' % (fmt_seq(W.kinds, Y), c, cp, nf, nc))
        for f in fails[:6]: print('    FAIL', f)
