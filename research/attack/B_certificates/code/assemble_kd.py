"""Assemble one certificate per universal-anchor world (no finite leaves) into kd_release/certs/kd_certs.json.gz"""
import json, gzip, sys
B = '/home/user/matematik/kazazi/attack/B_certificates'
files = ['KU_univb_last2_d4', 'KU_univb_nofin_redo', 'KU_univb_d3_xf_0', 'KU_univb_d3_xf_1', 'KU_univb_d3_xf_2', 'KU_univb_d3_fails2',
         'KU_univb_d2_fails_p0', 'KU_univb_d2_fails_p1', 'KU_univb_d2_extra_p0', 'KU_univb_d2_extra_p1',
         'KU_rotb_d2_p0', 'KU_rotb_d2_p1']
def has_finite(node):
    return node['t'] == 'finite' or any(has_finite(c) for c in node.get('ch', []))
def wkey(w):
    k, xp, E, N, T0 = w
    return (k, tuple(xp), tuple(sorted(tuple(sorted(e)) for e in E)), tuple(sorted(tuple(sorted(e)) for e in N)), tuple(sorted(T0)))
chosen = {}; src = {}
for f in files:
    s = open(B + '/certs/%s.json' % f).read()
    d = None
    for cand in (s, s[:s.rfind('},{"idx"')+1] + '],"fails":[]}' if '},{"idx"' in s else s + '],"fails":[]}'):
        try: d = json.loads(cand); break
        except Exception: pass
    if d is None: print('skip (unreadable)', f); continue
    n_used = 0
    for rt in d['roots']:
        if has_finite(rt['cert']): continue
        k = wkey(rt['world'])
        if k in chosen: continue
        chosen[k] = {'world': rt['world'], 'cert': rt['cert']}; src[k] = f; n_used += 1
    print(f, 'roots', len(d['roots']), 'used', n_used)
roots = list(chosen.values())
with gzip.open(B + '/kd_release/certs/kd_certs.json.gz', 'wt') as g:
    json.dump({'step_k': 1, 'rules': 'L (jd<=1), R (cycle rotation, universal anchor), S (Lemma 1 split), UNIVB; no finite leaves, no SI',
               'roots': roots}, g, separators=(',', ':'))
print('assembled', len(roots), 'roots')
