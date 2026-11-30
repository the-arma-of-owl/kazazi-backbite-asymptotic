"""mutation tests for dcheck.py: each mutation of a valid certificate must be rejected"""
import json, sys, random, copy
sys.path.insert(0, '.')
import dcheck
def nodes(n, acc):
    acc.append(n)
    if n['t'] == 'split':
        for k in n['ch']: nodes(k, acc)
    return acc
d = json.load(open(sys.argv[1])); rng = random.Random(int(sys.argv[2])); trials = int(sys.argv[3])
res = {}
def run(cert):
    try: dcheck.check(cert, True, 0); return True
    except AssertionError: return False
    except Exception as ex: return False
roots = [r for r in d['roots'] if r['cert']['t'] == 'split']
for t in range(trials):
    r = copy.deepcopy(rng.choice(roots)); cert = r['cert']; ns = nodes(cert, [])
    kind = rng.choice(['dropchild', 'chainstep', 'swapc', 'dropfact', 'chainend', 'Yperm'])
    sp = [n for n in ns if n['t'] == 'split']; lv = [n for n in ns if n['t'] == 'leaf' and len(n['chain']) > 2]
    if kind == 'dropchild':
        n = rng.choice(sp)
        if len(n['ch']) < 2: continue
        del n['ch'][rng.randrange(len(n['ch']))]
    elif kind == 'chainstep':
        if not lv: continue
        n = rng.choice(lv); del n['chain'][rng.randrange(1, len(n['chain'])-1)]
    elif kind == 'chainend':
        if not lv: continue
        n = rng.choice(lv); n['chain'] = n['chain'][:-1]
    elif kind == 'swapc':
        n = rng.choice(sp)
        if n['c'] == n['cp']: continue
        n['c'], n['cp'] = n['cp'], n['c']
    elif kind == 'dropfact':
        # weaken the facts of a leaf world: remove one E fact not implied by junctions
        cand = [n for n in ns if n['t'] == 'leaf']
        n = rng.choice(cand)
        if not n['w'][2]: continue
        e = rng.randrange(len(n['w'][2])); del n['w'][2][e]
    elif kind == 'Yperm':
        n = rng.choice(sp); Y = n['Y']
        if len(Y) < 3: continue
        i, j = rng.sample(range(len(Y)-1), 2); Y[i], Y[j] = Y[j], Y[i]
    ok = run(cert)
    res.setdefault(kind, [0, 0]); res[kind][0] += 1; res[kind][1] += (not ok)
print('mutation: [tried, rejected]', res)
# strengthening mutation: add a new E fact to one child of a split -> the case it covered must fail
res2 = [0, 0]
for t in range(trials):
    r = copy.deepcopy(rng.choice(roots)); cert = r['cert']; ns = nodes(cert, [])
    sp = [n for n in ns if n['t'] == 'split']
    n = rng.choice(sp); ch = rng.choice(n['ch'])
    w = ch['w']; pts = [i for i, x in enumerate(w[0]) if x == 'P']
    E = set(tuple(sorted(e)) for e in w[2]); NN = set(tuple(sorted(e)) for e in w[3])
    cand = [(a, b) for a in pts for b in pts if a < b and (a, b) not in E and (a, b) not in NN]
    if not cand: continue
    w[2].append(list(rng.choice(cand)))
    ok = run(cert); res2[0] += 1; res2[1] += (not ok)
print('strengthen-child mutation [tried, rejected]', res2)
