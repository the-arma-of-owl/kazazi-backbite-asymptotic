"""Mutation tests for the Ore checker (verify_cert_ore.py ... univb nofinite ore).
usage: mutate_ore.py ore_certs.json(.gz) kd_certs.json(.gz) scratch.json"""
import json, gzip, copy, random, subprocess, sys
def load(fn): return json.load(gzip.open(fn, 'rt')) if fn.endswith('.gz') else json.load(open(fn))
ore = load(sys.argv[1]); kd = load(sys.argv[2]); SCR = sys.argv[3]
CHK = __file__.replace('mutate_ore.py', 'verify_cert_ore.py')
def run(d, mode=('univb', 'nofinite', 'ore'), checker=None):
    json.dump(d, open(SCR, 'w'))
    p = subprocess.run([sys.executable, checker or CHK, SCR, '1'] + list(mode), capture_output=True, text=True)
    return 'VERIFIED' in p.stdout
def splits(node, acc):
    if node['t'] == 'split':
        acc.append(node)
        for c in node['ch']: splits(c, acc)
    return acc
rng = random.Random(7)
with_split = [r for r in ore['roots'] if splits(r['cert'], [])]
res = {}
def tally(k, ok): res.setdefault(k, [0, 0]); res[k][0] += 1; res[k][1] += ok
for t in range(20):
    r = copy.deepcopy(rng.choice(with_split)); d = {'roots': [r]}
    tally('unmutated accepted', run(d))
    sp = rng.choice(splits(r['cert'], []))
    if len(sp['ch']) > 1:
        del sp['ch'][rng.randrange(len(sp['ch']))]; tally('dropped child rejected', not run(d))
for t in range(20):
    r = copy.deepcopy(rng.choice(with_split)); d = {'roots': [r]}
    sp = rng.choice(splits(r['cert'], []))
    # the Ore adjacency case: a child whose E contains the pair (c, c') -- remove such children
    c, cp = sp['c'], sp['cp']
    if isinstance(c, int) and isinstance(cp, int):
        pr = sorted((c, cp)); before = len(sp['ch'])
        sp['ch'] = [ch for ch in sp['ch'] if pr not in [sorted(e) for e in ch['w'][2]]]
        if len(sp['ch']) < before: tally('adjacency case removed rejected', not run(d))
for t in range(20):
    r = copy.deepcopy(rng.choice(with_split)); d = {'roots': [r]}
    sp = rng.choice(splits(r['cert'], []))
    sp['cp'] = sp['c']; tally("c' := c rejected", not run(d))
kd_cc = [r for r in kd['roots'] if any(s['c'] == s['cp'] for s in splits(r['cert'], []))]
for t in range(10):
    d = {'roots': [copy.deepcopy(rng.choice(kd_cc))]}
    tally('KD certificate with c = c\' rejected in ore mode', not run(d))
    tally('same certificate accepted in KD mode', run(d, mode=('univb', 'nofinite')))
for t in range(10):
    d = {'roots': [copy.deepcopy(rng.choice(with_split))]}
    tally('Ore certificate rejected by the KD rule', not run(d, mode=('univb', 'nofinite')))
print('mutation tests:', {k: '%d/%d' % (v[1], v[0]) for k, v in res.items()})
