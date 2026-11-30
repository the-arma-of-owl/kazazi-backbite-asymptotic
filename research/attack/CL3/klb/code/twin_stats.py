"""Statistics of the reversal (twin) steps used in certificates: shape (front items, block items, tail items)."""
import sys, os, json
from collections import Counter
sys.path.insert(0, os.path.dirname(__file__))
import verify_cert2 as V
C = Counter(); EX = {}
def walk(node):
    t = node['t']
    w = node['w']
    W = V.Wd(w[0], w[1], [tuple(e) for e in w[2]], [tuple(e) for e in w[3]], w[4], w[5] if len(w) > 5 else (), w[6] if len(w) > 6 else ())
    if t == 'leaf':
        K = V.known(W); ch = [V.norm(W, z) for z in node['chain']]
        for z1, z2 in zip(ch, ch[1:]):
            if V.jdist(W, z1, z2) <= 1: continue
            if V.ROTB and V.cycle_canon(W, z1) is not None and V.cycle_canon(W, z1) == V.cycle_canon(W, z2): continue
            r = len(z1); diff = [i for i in range(r) if z1[i] != z2[i]]
            a, c = diff[0], diff[-1]
            kinds = lambda lo, hi: ''.join(W.k[V.it(z1[i])] for i in range(lo, hi))
            key = (kinds(0, a), kinds(a, c + 1), kinds(c + 1, r - 1))
            C[(len(key[0]), len(key[1]), len(key[2]))] += 1
            EX.setdefault((len(key[0]), len(key[1]), len(key[2])), (z1, z2))
    for ch in node.get('ch', []): walk(ch)
    for k in ('cases',):
        for ch in node.get(k, []) or []:
            if isinstance(ch, dict): walk(ch)
V.ROTB = True
for fn in sys.argv[1:]:
    d = json.load(open(fn))
    for rt in d['roots']: walk(rt['cert'])
for k, v in sorted(C.items()): print('front %d block %d tail %d : %d   e.g. %s' % (k + (v, EX[k][0])))
