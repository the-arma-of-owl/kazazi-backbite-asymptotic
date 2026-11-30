"""Classify the twin steps of certificate files: length of the part after the run (items) and whether it is a
single point (RL_S1 = C empty or one vertex)."""
import json, sys
sys.path.insert(0, 'code')
import verify_cert2 as V
from collections import Counter
def walk(n):
    yield n
    if n['t'] == 'split':
        for c in n['ch']: yield from walk(c)
for fn in sys.argv[1:]:
    d = json.load(open(fn)); C = Counter()
    for root in d['roots']:
        for n in walk(root['cert']):
            if n['t'] != 'leaf': continue
            w = n['w']; W = V.Wd(w[0], w[1], [tuple(e) for e in w[2]], [tuple(e) for e in w[3]], w[4], w[5] if len(w) > 5 else ())
            ch = [V.norm(W, z) for z in n['chain']]
            for z1, z2 in zip(ch, ch[1:]):
                if V.jdist(W, z1, z2) <= 1: continue
                c1 = V.cycle_canon(W, z1)
                if c1 is not None and c1 == V.cycle_canon(W, z2): continue
                r = len(z1); diff = [t for t in range(r) if z1[t] != z2[t]]; c = diff[-1]
                tl = r - 2 - c
                kind = 'C=()' if tl == 0 else ('C=point' if tl == 1 and W.k[V.it(z1[r-2])] == 'P' else 'C=longer(%d items)' % tl)
                C[kind] += 1
    print(fn, dict(C))
