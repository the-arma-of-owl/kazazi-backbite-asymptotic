"""Assemble a certificate for a world from certificates of segment-length refinements (greedy recursion:
if the world itself has a certificate use it, else split its first segment item into (P), (P,P), (P,S,P)).
usage: assemble2.py worldfile out.json maxdepth cert1.json [cert2.json ...]"""
import sys, json, os
sys.path.insert(0, os.path.dirname(__file__))
import verify_cert2 as V
from assemble_segsplit import parse, jw
def load_certs(files):
    certs = {}
    for fn in files:
        try: d = json.load(open(fn))
        except Exception: continue
        for rt in d['roots']:
            rw = rt['world']
            R = V.Wd(rw[0], rw[1], [tuple(e) for e in rw[2]], [tuple(e) for e in rw[3]], rw[4], rw[5] if len(rw) > 5 else ())
            certs[R.key()] = rt['cert']
    return certs
def build(W, certs, depth, missing, memo=None):
    """try every segment as the split item; return a certificate node or None"""
    if memo is None: memo = {}
    k = (W.key(), depth)
    if k in memo: return memo[k]
    if W.key() in certs: memo[k] = certs[W.key()]; return memo[k]
    segs = [i for i in range(len(W.k)) if W.k[i] == 'S']
    res = None
    if segs and depth > 0:
        for i in segs:
            ch = []
            for parts in (['P'], ['P', 'P'], ['P', 'S', 'P']):
                W2, _, _, _ = V.refine(W, i, parts, (), ())
                c = build(W2, certs, depth - 1, [], memo)
                if c is None: break
                ch.append(c)
            if len(ch) == 3:
                res = {'w': jw(W), 't': 'segsplit', 'seg': i, 'ch': ch}; break
    if res is None: missing.append(W)
    memo[k] = res
    return res
if __name__ == '__main__':
    roots = [parse(l) for l in open(sys.argv[1]).read().strip().split('\n')]
    out = sys.argv[2]; maxd = int(sys.argv[3]); certs = load_certs(sys.argv[4:])
    allroots = []; allmissing = 0
    for idx, W in enumerate(roots):
        missing = []
        c = build(W, certs, maxd, missing)
        if missing:
            allmissing += len(missing)
            print('root %d: %d missing leaves, e.g.' % (idx, len(missing)), [(''.join(m.k), m.xp) for m in missing[:3]])
        else:
            allroots.append({'idx': idx, 'world': jw(W), 'cert': c})
    json.dump({'step_k': 1, 'si': None, 'roots': allroots, 'fails': []}, open(out, 'w'))
    print('assembled %d of %d roots into %s (missing leaves: %d)' % (len(allroots), len(roots), out, allmissing))
