"""Coverage for RL_S: the 18 root worlds (|A| in {1,2,>=3} x |B| in {2,>=3} x |C| in {0,1,>=2}) must each be the
root of a certificate verified in mode 'inds'.  The root worlds are regenerated here from the shape definitions
(independent of data/rls_named.txt).  usage: check_rls_roots.py cert1.json [cert2.json ...]"""
import json, sys, itertools
sys.path.insert(0, 'code')
import verify_cert2 as V
def root_world(A, B, C):
    kinds = A + B + C + ['P']; r = len(kinds)
    iA = list(range(len(A))); iB = list(range(len(A), len(A)+len(B))); iC = list(range(len(A)+len(B), r-1))
    xp = iA + [(i if kinds[i] == 'P' else ~i) for i in reversed(iB)] + iC + [r-1]
    E = [(iC[0], r-1)] if len(C) == 2 else []
    return V.Wd(kinds, xp, E, [], [], iB)
shapesA = {'|A|=1': ['P'], '|A|=2': ['P', 'P'], '|A|>=3': ['P', 'S', 'P']}
shapesB = {'|B|=2': ['P', 'P'], '|B|>=3': ['P', 'S', 'P']}
shapesC = {'C=()': [], '|C|=1': ['P'], '|C|>=2': ['P', 'S']}
if '--s1' in sys.argv or '--s1ref' in sys.argv: del shapesC['|C|>=2']   # RL_S1: C empty or a single vertex
need = {}
REF = '--s1ref' in sys.argv
for (a, A), (bn, B), (c, C) in itertools.product(shapesA.items(), shapesB.items(), shapesC.items()):
    if REF and a == '|A|>=3' and bn == '|B|>=3': continue      # replaced by the refined shapes below
    need[root_world(A, B, C).key()] = '%s %s %s' % (a, bn, c)
if REF:
    # |A| >= 3 and |B| >= 3 split by exact lengths 3, 4 and >= 5 (second and second-to-last vertices named)
    rA = {'|A|=3': ['P','P','P'], '|A|=4': ['P','P','P','P'], '|A|>=5': ['P','P','S','P','P']}
    rB = {'|B|=3': ['P','P','P'], '|B|=4': ['P','P','P','P'], '|B|>=5': ['P','P','S','P','P']}
    for (a, A), (bn, B), (c, C) in itertools.product(rA.items(), rB.items(), shapesC.items()):
        need[root_world(A, B, C).key()] = '%s %s %s' % (a, bn, c)
have = set()
for fn in [a for a in sys.argv[1:] if not a.startswith('--')]:
    d = json.load(open(fn))
    for root in d['roots']:
        rw = root['world']
        R = V.Wd(rw[0], rw[1], [tuple(e) for e in rw[2]], [tuple(e) for e in rw[3]], rw[4], rw[5] if len(rw) > 5 else ())
        have.add(R.key())
missing = [v for k, v in need.items() if k not in have]
print('RL_S root worlds: needed %d, present %d, missing %d' % (len(need), len(need) - len(missing), len(missing)))
for m in missing: print('  MISSING', m)
