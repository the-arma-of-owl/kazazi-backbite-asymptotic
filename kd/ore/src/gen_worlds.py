"""Regenerate the universal-anchor worlds from all abstract configurations with 4 <= n <= NMAX
(default 19, the bound of Lemma 4.6) and compare with data/ku_worlds.txt.
Usage (from kd_release/):  python3 src/gen_worlds.py [NMAX]"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
from klu import ku_worlds
from export_worlds import wline
nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 19
ws = sorted(ku_worlds(nmax).values(), key=lambda t: (t[0].r, t[0].key()))
lines = [wline(W) for W, c in ws]
print('n <= %d: %d worlds' % (nmax, len(lines)))
shipped = [l.strip() for l in open(os.path.join(ROOT, 'data', 'ku_worlds.txt')) if l.strip()]
print('identical to data/ku_worlds.txt:', sorted(lines) == sorted(shipped))
