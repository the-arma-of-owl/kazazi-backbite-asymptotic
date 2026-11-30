"""Combine the Rule-N top step for the last world with the certificates of its two children."""
import json, glob, sys
B = '/home/user/matematik/kazazi/attack/B_certificates'
def first_root(pattern):
    for f in sorted(glob.glob(pattern)):
        try: d = json.load(open(f))
        except Exception: continue
        if d['roots']: return d['roots'][0]
    return None
A = first_root(B + '/certs/ORE_dN_childA_d*.json'); Bc = first_root(B + '/certs/ORE_dN_childB_d*.json')
assert A and Bc, 'children not both proved'
line = open(B + '/data/ore_last1.txt').read().split()
r = int(line[0]); kinds = line[1]; xp = list(map(int, line[2:2+r])); p = 2 + r
ne = int(line[p]); p += 1; E = [[int(line[p+2*i]), int(line[p+2*i+1])] for i in range(ne)]; p += 2*ne
nn = int(line[p]); p += 1; N = [[int(line[p+2*i]), int(line[p+2*i+1])] for i in range(nn)]
w = [kinds, xp, E, N, []]
cert = {'w': w, 't': 'name', 'item': 13, 'end': 'last', 'ch': [A['cert'], Bc['cert']]}
json.dump({'step_k': 1, 'si': None, 'roots': [{'idx': 0, 'world': w, 'cert': cert}]}, open(B + '/certs/ORE_dN_final.json', 'w'))
print('combined: child A depth file ok, child B ok')
