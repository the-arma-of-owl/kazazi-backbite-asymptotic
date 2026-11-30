import json, copy, random, subprocess, sys
data = json.load(open('../certs/L2_partial.json'))
def splits(node, acc):
    if node['t'] == 'split':
        acc.append(node)
        for c in node['ch']: splits(c, acc)
    return acc
def leaves(node, acc):
    if node['t'] == 'leaf': acc.append(node)
    for c in node.get('ch', []): leaves(c, acc)
    return acc
rng = random.Random(3)
res = {'drop_child': [0, 0], 'swap_c': [0, 0], 'cut_chain': [0, 0], 'step0': [0, 0]}
def run(d, k=1):
    json.dump(d, open('/tmp/claude-1000/-home-user/1db30d0e-7ff9-42a8-9b0a-f3687adefb44/scratchpad/mut.json', 'w'))
    p = subprocess.run([sys.executable, 'verify_cert.py', '/tmp/claude-1000/-home-user/1db30d0e-7ff9-42a8-9b0a-f3687adefb44/scratchpad/mut.json', str(k), 'si'], capture_output=True, text=True)
    return 'VERIFIED' in p.stdout
for trial in range(25):
    d = copy.deepcopy(data); r = rng.choice([x for x in d['roots'] if splits(x['cert'], [])])
    d['roots'] = [r]
    sp = rng.choice(splits(r['cert'], []))
    if len(sp['ch']) > 1:
        del sp['ch'][rng.randrange(len(sp['ch']))]
        res['drop_child'][0] += 1; res['drop_child'][1] += (not run(d))
for trial in range(25):
    d = copy.deepcopy(data); r = rng.choice([x for x in d['roots'] if splits(x['cert'], [])]); d['roots'] = [r]
    sp = rng.choice(splits(r['cert'], []))
    if sp['c'] != sp['cp']:
        sp['c'], sp['cp'] = sp['cp'], sp['c']; res['swap_c'][0] += 1; res['swap_c'][1] += (not run(d))
for trial in range(25):
    d = copy.deepcopy(data); r = rng.choice(d['roots']); d['roots'] = [r]
    lv = [l for l in leaves(r['cert'], []) if len(l['chain']) > 2]
    if not lv: continue
    l = rng.choice(lv); del l['chain'][rng.randrange(1, len(l['chain'])-1)]
    res['cut_chain'][0] += 1; res['cut_chain'][1] += (not run(d))
d = copy.deepcopy(data); res['step0'] = [1, int(not run(d, 0))]
print('mutations: [tried, rejected]', res)
