import sys
from anch import *
from worldgen import pure_worlds
from prover import Prover
W = pure_worlds(2)[int(sys.argv[1])]
P = Prover(1, si=True, finite=12)
Y = tuple(range(W.r)); c = sys.argv[2]; cp = sys.argv[3]
c = c if c in 'FL' else int(c); cp = cp if cp in 'FL' else int(cp)
ch = split_children(W, Y, c, cp)
print('WORLD', W); print('split X', c, cp, '->', len(ch), 'children')
for x in ch:
    a, comp, chain = P.leaf(x)
    if chain is None:
        d = P.prove(x, int(sys.argv[4]) if len(sys.argv) > 4 else 1)
        print('  FAIL' if d is None else '  closed-with-split', x)
