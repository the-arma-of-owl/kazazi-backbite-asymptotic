"""Audit of the existing KL_b certificates (read-only on B_certificates):
 1. load every KLb_*.json / klb_d4/*.json that parses; verify each with the independent checker (rotb, finite <= 12)
 2. coverage of the 156 needed worlds (data/klb_needed3_keys.pkl, copied from B) by VERIFIED roots."""
import json, sys, glob, os, pickle, io, contextlib
sys.path.insert(0, os.path.dirname(__file__))
import verify_cert as V
import anch
need = pickle.load(open(os.path.join(os.path.dirname(__file__), '../data/klb_needed3_keys.pkl'), 'rb'))
def key_of(rw):
    W = anch.World(list(rw[0]), rw[1], [tuple(e) for e in rw[2]], [tuple(e) for e in rw[3]], rw[4])
    return W.key()
B = '/home/user/matematik/kazazi/attack/B_certificates/certs/'
files = sorted(glob.glob(B + 'KLb_*.json') + glob.glob(B + 'klb_d4/*.json'))
covered = {}
for fn in files:
    if os.path.getsize(fn) == 0: print('EMPTY', os.path.basename(fn)); continue
    try: d = json.load(open(fn))
    except Exception as e: print('UNPARSABLE', os.path.basename(fn), str(e)[:60]); continue
    V.ROTB = True; V.STATS = {'leaf': 0, 'finite': 0, 'split': 0, 'cases': 0, 'steps': 0}
    ok = 0; bad = 0
    for root in d['roots']:
        try:
            W = V.check(root['cert'], 1, None, 12)
            rw = root['world']
            R = V.Wd(rw[0], rw[1], [tuple(e) for e in rw[2]], [tuple(e) for e in rw[3]], rw[4])
            assert R.key() == W.key()
            ok += 1
            k = key_of(rw)
            covered.setdefault(k, []).append(os.path.basename(fn))
        except AssertionError as e:
            bad += 1; print('  REJECTED root in', os.path.basename(fn), str(e)[:100])
    print('%-48s roots=%d verified=%d rejected=%d %s' % (os.path.basename(fn), len(d['roots']), ok, bad, V.STATS)); sys.stdout.flush()
cov = [k for k in need if k in covered]
print('needed', len(need), 'covered by verified certificates', len(cov), 'missing', len(need) - len(cov))
pickle.dump({'covered': covered}, open(os.path.join(os.path.dirname(__file__), '../data/audit_covered.pkl'), 'wb'))
for k in need:
    if k not in covered: print('MISSING', anch.World(*k).kinds, anch.World(*k).xp)
