"""Coverage of the 156 needed KL_b worlds by VERIFIED certificates: the 141 roots verified by audit_klb.py
(data/audit_covered.pkl) and the roots of certs/final/klb15_*.json verified here in mode a2ob (RL_b steps only)."""
import sys, os, glob, json, pickle
sys.path.insert(0, os.path.dirname(__file__))
import verify_cert2 as V
import anch
need = pickle.load(open(os.path.join(os.path.dirname(__file__), '../data/klb_needed3_keys.pkl'), 'rb'))
cov = pickle.load(open(os.path.join(os.path.dirname(__file__), '../data/audit_covered.pkl'), 'rb'))['covered']
have = set(k for k in need if k in cov)
n_old = len(have)
V.ROTB = True; V.TWIN = 'a2o'; V.TWIN_B = True   # only RL_b steps (proved by hand)
for fn in sorted(glob.glob(os.path.join(os.path.dirname(__file__), '../certs/final/klb15_*.json'))):
    d = json.load(open(fn))
    for root in d['roots']:
        Wc = V.check(root['cert'], 1, None, 12)
        rw = root['world']
        R = V.Wd(rw[0], rw[1], [tuple(e) for e in rw[2]], [tuple(e) for e in rw[3]], rw[4], rw[5] if len(rw) > 5 else ())
        assert R.key() == Wc.key()
        k = anch.World(list(rw[0]), rw[1], [tuple(e) for e in rw[2]], [tuple(e) for e in rw[3]], rw[4]).key()
        have.add(k)
print('needed %d; covered by the 141 audited certificates: %d; total covered now: %d; missing: %d'
      % (len(need), n_old, len(have & set(need)), len(set(need) - have)))
for k in set(need) - have: print('  MISSING', anch.World(*k).kinds, anch.World(*k).xp)
