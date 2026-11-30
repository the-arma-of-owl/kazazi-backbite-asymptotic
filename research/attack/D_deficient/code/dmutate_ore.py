"""mutation tests for dcheck.py in Ore mode"""
import json, sys, random, copy
sys.path.insert(0, '.')
import dcheck
dcheck.ORE = True
def nodes(n, acc):
    acc.append(n)
    if n['t'] == 'split':
        for k in n['ch']: nodes(k, acc)
    return acc
d = json.load(open(sys.argv[1])); rng = random.Random(int(sys.argv[2])); trials = int(sys.argv[3])
def run(cert):
    try: dcheck.check(cert, True, 0); return True
    except AssertionError: return False
roots = [r for r in d['roots'] if r['cert']['t'] == 'split']
print('roots with splits', len(roots))
base_ok = sum(run(copy.deepcopy(r['cert'])) for r in roots[:50]); print('unmutated accepted', base_ok, '/ 50')
res = {}
for t in range(trials):
    r = copy.deepcopy(rng.choice(roots)); cert = r['cert']; ns = nodes(cert, []); sp = [n for n in ns if n['t'] == 'split']
    n = rng.choice(sp)
    kind = rng.choice(['dropchild', 'dropadj', 'swapc', 'samec', 'strengthen'])
    if kind == 'dropchild':
        if len(n['ch']) < 2: continue
        del n['ch'][rng.randrange(len(n['ch']))]
    elif kind == 'dropadj':
        # drop the child that adds the adjacency c~c' (the child whose N lacks the pair and whose E has it)
        c, cp = n['c'], n['cp']
        if not (isinstance(c, int) and isinstance(cp, int)): continue
        pr = sorted((c, cp)); idx = [i for i, k in enumerate(n['ch']) if pr in [sorted(e) for e in k['w'][2]] and len(k['w'][0]) == len(n['w'][0])]
        if not idx: continue
        del n['ch'][idx[0]]
    elif kind == 'swapc':
        if n['c'] == n['cp']: continue
        n['c'], n['cp'] = n['cp'], n['c']
    elif kind == 'samec':
        n['cp'] = n['c']
    elif kind == 'strengthen':
        ch = rng.choice(n['ch']); w = ch['w']; pts = [i for i, x in enumerate(w[0]) if x == 'P']
        E = set(tuple(sorted(e)) for e in w[2]); NN = set(tuple(sorted(e)) for e in w[3])
        cand = [(a, b) for a in pts for b in pts if a < b and (a, b) not in E and (a, b) not in NN]
        if not cand: continue
        w[2].append(list(rng.choice(cand)))
    ok = run(cert)
    res.setdefault(kind, [0, 0]); res[kind][0] += 1; res[kind][1] += (not ok)
print('Ore-mode mutation [tried, rejected]', res)
