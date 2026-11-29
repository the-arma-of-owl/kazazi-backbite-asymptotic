import json, copy, random, subprocess, sys
fn = sys.argv[1]; flag = sys.argv[2]
data = json.load(open(fn))
SCR = '/tmp/claude-1000/-home-taoe/1db30d0e-7ff9-42a8-9b0a-f3687adefb44/scratchpad/mutku.json'
def splits(node, acc):
    if node['t'] == 'split':
        acc.append(node)
        for c in node['ch']: splits(c, acc)
    return acc
def leaves(node, acc):
    if node['t'] == 'leaf': acc.append(node)
    for c in node.get('ch', []): leaves(c, acc)
    return acc
def run(d, k=1, fl=flag):
    json.dump(d, open(SCR, 'w'))
    p = subprocess.run([sys.executable, 'verify_cert.py', SCR, str(k), fl, 'nofinite'], capture_output=True, text=True)
    return 'VERIFIED' in p.stdout
rng = random.Random(5)
res = {'drop_child': [0, 0], 'swap_c': [0, 0], 'cut_chain': [0, 0], 'no_univb_flag': [0, 0], 'unmutated_ok': [0, 0]}
roots = data['roots']
for t in range(20):
    r = rng.choice([x for x in roots if splits(x['cert'], [])]); d = {'roots': [copy.deepcopy(r)]}
    res['unmutated_ok'][0] += 1; res['unmutated_ok'][1] += run(d)
    sp = rng.choice(splits(d['roots'][0]['cert'], []))
    if len(sp['ch']) > 1:
        del sp['ch'][rng.randrange(len(sp['ch']))]; res['drop_child'][0] += 1; res['drop_child'][1] += (not run(d))
for t in range(20):
    r = rng.choice([x for x in roots if splits(x['cert'], [])]); d = {'roots': [copy.deepcopy(r)]}
    sp = rng.choice(splits(d['roots'][0]['cert'], []))
    if sp['c'] != sp['cp']:
        sp['c'], sp['cp'] = sp['cp'], sp['c']; res['swap_c'][0] += 1; res['swap_c'][1] += (not run(d))
for t in range(20):
    r = rng.choice(roots); d = {'roots': [copy.deepcopy(r)]}
    lv = [l for l in leaves(d['roots'][0]['cert'], []) if len(l['chain']) > 2]
    if not lv: continue
    l = rng.choice(lv); del l['chain'][rng.randrange(1, len(l['chain']) - 1)]
    res['cut_chain'][0] += 1; res['cut_chain'][1] += (not run(d))
for t in range(10):
    r = rng.choice(roots); d = {'roots': [copy.deepcopy(r)]}
    res['no_univb_flag'][0] += 1; res['no_univb_flag'][1] += (not run(d, fl='none'))
print('mutations [tried, rejected] (unmutated_ok = [tried, accepted]):', res)
