"""Coverage check for KL_b: every NEEDED world (exit scheme c >= 1, see klb_scheme.py) must be the root of a
certificate in one of the given JSON files (certificates are checked separately by verify_cert.py)."""
import sys, json, pickle
from anch import World
import os
need = pickle.load(open(os.environ.get('NEEDKEYS', '../data/klb_needed_keys.pkl'), 'rb'))
have = set()
for fn in sys.argv[1:]:
    d = json.load(open(fn))
    for rt in d['roots']:
        k, xp, E, N, T0 = rt['world']
        W = World(list(k), xp, [tuple(e) for e in E], [tuple(e) for e in N], T0)
        have.add(W.key())
missing = [k for k in need if k not in have]
print('needed', len(need), 'certified', len(need) - len(missing), 'missing', len(missing))
for k in missing[:50]: print('MISSING', World(*k))
