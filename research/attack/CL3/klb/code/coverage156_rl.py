"""Coverage of the 156 needed KL_b worlds: (1) unconditional = 141 audited roots + certs/final/klb15_*.json
verified in mode a2ob (RL_b steps only, RL_b PROVED); (2) conditional on RL = (1) + certs/final_rl/klbRL_*.json
verified in mode a2o (reversal steps for any run (A,B,C,b) -> (A,B^R,C,b), i.e. the Reversal Lemma RL)."""
import sys, os, glob, json, pickle
sys.path.insert(0, os.path.dirname(__file__))
import verify_cert2 as V
import anch
D = os.path.dirname(__file__)
need = set(pickle.load(open(os.path.join(D, '../data/klb_needed3_keys.pkl'), 'rb')))
cov = pickle.load(open(os.path.join(D, '../data/audit_covered.pkl'), 'rb'))['covered']
def run(pattern, twin_b):
    V.ROTB = True; V.TWIN = 'a2o'; V.TWIN_B = twin_b
    got = {}
    for fn in sorted(glob.glob(os.path.join(D, pattern))):
        d = json.load(open(fn))
        for root in d['roots']:
            Wc = V.check(root['cert'], 1, None, 12)
            rw = root['world']
            R = V.Wd(rw[0], rw[1], [tuple(e) for e in rw[2]], [tuple(e) for e in rw[3]], rw[4], rw[5] if len(rw) > 5 else ())
            assert R.key() == Wc.key()
            k = anch.World(list(rw[0]), rw[1], [tuple(e) for e in rw[2]], [tuple(e) for e in rw[3]], rw[4]).key()
            got[k] = os.path.basename(fn)
    return got
old = set(k for k in need if k in cov)
unc = old | set(run('../certs/final/klb15_*.json', True))
rl = run('../certs/final_rl/klbRL_*.json', False)
con = unc | set(rl)
print('needed %d; audited %d; unconditional (RL_b only) %d; with RL steps %d; missing %d'
      % (len(need), len(old), len(unc & need), len(con & need), len(need - con)))
for k in sorted(need - unc, key=str):
    print('  %-14s %s %s' % ('RL: ' + rl[k] if k in rl else 'MISSING', anch.World(*k).kinds, anch.World(*k).xp))
