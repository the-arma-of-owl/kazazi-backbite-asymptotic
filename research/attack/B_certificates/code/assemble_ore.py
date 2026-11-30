"""Assemble one Ore-mode certificate per universal-anchor world into ore_release/certs/ore_certs.json.gz.
Sources: certs/ORE_from_kd.json (KD certificates already admissible under Rule S_O) and every
certs/ORE_*.json produced by cprove_ore (ORE=1).  Finite leaves are excluded."""
import json, gzip, glob, os
B = '/home/user/matematik/kazazi/attack/B_certificates'
def has_finite(node):
    return node['t'] == 'finite' or any(has_finite(c) for c in node.get('ch', []))
def wkey(w):
    k, xp, E, N, T0 = w
    return (k, tuple(xp), tuple(sorted(tuple(sorted(e)) for e in E)), tuple(sorted(tuple(sorted(e)) for e in N)), tuple(sorted(T0)))
def load(fn):
    s = open(fn).read()
    for cand in (s, s[:s.rfind('},{"idx"')+1] + '],"fails":[]}' if '},{"idx"' in s else s + '],"fails":[]}'):
        try: return json.loads(cand)
        except Exception: pass
    return None
files = [B + '/certs/ORE_from_kd.json'] + sorted(f for f in glob.glob(B + '/certs/ORE_d*.json') if '_child' not in f) + sorted(glob.glob(B + '/certs/ORE_*/w_*.json'))
chosen = {}; per_world = [0]
for f in files:
    d = load(f)
    if d is None: print('skip (unreadable)', os.path.basename(f)); continue
    used = 0
    for rt in d['roots']:
        if has_finite(rt['cert']): continue
        k = wkey(rt['world'])
        if k in chosen: continue
        chosen[k] = {'world': rt['world'], 'cert': rt['cert']}; used += 1
    if used and '/w_' not in f: print(os.path.basename(f), 'roots', len(d['roots']), 'used', used)
    if used and '/w_' in f: per_world[0] += used
os.makedirs(B + '/ore_release/certs', exist_ok=True)
with gzip.open(B + '/ore_release/certs/ore_certs.json.gz', 'wt') as g:
    json.dump({'step_k': 1, 'rules': 'L (jd<=1), R (cycle rotation, universal anchor), S_O (Ore split: Lemma 1 for distinct non-adjacent c,c\' plus the case c~c\'), UNIVB; no finite leaves, no SI',
               'roots': list(chosen.values())}, g, separators=(',', ':'))
print('per-world files used', per_world[0]); print('assembled', len(chosen), 'roots')
