import sys, anch
from anch import *
from worldgen import pure_worlds
from prover import Prover
anch.SI_MODE = 'si'
W = pure_worlds(2)[int(sys.argv[1])]
P = Prover(1, si=True, finite=12); P.shiftY = True
Y = eval(sys.argv[2]) if sys.argv[2] != 'X' else tuple(range(W.r))
c = sys.argv[3]; cp = sys.argv[4]
c = c if c in 'FL' else int(c); cp = cp if cp in 'FL' else int(cp)
ch = split_children(W, Y, c, cp)
print('WORLD', W); print('split', fmt_seq(W.kinds, Y), c, cp, '->', len(ch), 'children')
for x in ch:
    a, comp, chain = P.leaf(x)
    if chain is None:
        d = P.prove(x, int(sys.argv[5]))
        print('  FAIL' if d is None else '  closed-with-split', x, flush=True)
