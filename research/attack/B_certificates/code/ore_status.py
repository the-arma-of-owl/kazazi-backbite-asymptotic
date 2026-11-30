"""Status of the KD-Ore certification: which of the 4486 worlds have Ore certificates (any source),
and a precise list of the others (world line, size, KD certificate depth and split types)."""
import json, gzip, glob, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
B = '/home/user/matematik/kazazi/attack/B_certificates'
def wkey(w):
    k, xp, E, N, T0 = w
    return (k, tuple(xp), tuple(sorted(tuple(sorted(e)) for e in E)), tuple(sorted(tuple(sorted(e)) for e in N)), tuple(sorted(T0)))
def load(fn):
    s = open(fn).read()
    for cand in (s, s[:s.rfind('},{"idx"')+1] + '],"fails":[]}' if '},{"idx"' in s else s + '],"fails":[]}'):
        try: return json.loads(cand)
        except Exception: pass
    return None
have = set()
for f in [B + '/certs/ORE_from_kd.json'] + glob.glob(B + '/certs/ORE_d*.json') + glob.glob(B + '/certs/ORE_*/w_*.json'):
    d = load(f)
    if d: have |= {wkey(r['world']) for r in d['roots']}
kd = json.load(gzip.open(B + '/kd_release/certs/kd_certs.json.gz', 'rt'))
def depth(n): return 0 if n['t'] != 'split' else 1 + max(depth(c) for c in n['ch'])
def kinds(n, acc):
    if n['t'] == 'split':
        acc.add('c=cp' if n['c'] == n['cp'] else ('F/L' if not (isinstance(n['c'], int) and isinstance(n['cp'], int)) else 'pair'))
        for c in n['ch']: kinds(c, acc)
    return acc
missing = [r for r in kd['roots'] if wkey(r['world']) not in have]
print('Ore-certified worlds: %d of %d; missing %d' % (len(kd['roots']) - len(missing), len(kd['roots']), len(missing)))
if len(sys.argv) > 1:
    from anch import World
    from export_worlds import wline
    with open(sys.argv[1], 'w') as out:
        for r in missing:
            k, xp, E, N, T0 = r['world']
            W = World(list(k), xp, [tuple(e) for e in E], [tuple(e) for e in N], T0)
            out.write('%s\t# items %d, KD depth %d, KD split types %s\n' % (wline(W), len(k), depth(r['cert']), sorted(kinds(r['cert'], set()))))
