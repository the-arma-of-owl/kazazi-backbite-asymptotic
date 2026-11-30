import sys, anch
from anch import World, add_facts
from worldgen import pure_worlds
from prover import Prover, tree_stats
anch.SI_MODE = 'si'
ws = pure_worlds(2)
P = Prover(1, si=True, finite=12)
for idx in [12, 16, 17, 21, 22, 28, 29, 31, 32]:
    W = ws[idx]
    pts = [i for i, k in enumerate(W.kinds) if k == 'P']
    b = W.r - 1
    if W.kinds[b] != 'P':
        print(idx, 'anchor is a segment; skip'); continue
    W2 = add_facts(W, [(p, b) for p in pts if p != b])
    d = None
    for dd in range(3):
        d = P.prove(W2, dd)
        if d: break
    print(idx, W2, '->', tree_stats(d) if d else None, flush=True)
