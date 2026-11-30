"""Coverage: every one of the generated universal-anchor worlds (data/ku_worlds.txt) is the root of a
certificate in the given file(s).  Usage: python3 src/coverage_ku.py certs/kd_certs.json.gz"""
import sys, json, gzip, os
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
def key_from_line(l):
    t = l.split(); r = int(t[0]); kinds = t[1]; xp = list(map(int, t[2:2+r])); p = 2 + r
    ne = int(t[p]); p += 1; E = [tuple(sorted((int(t[p+2*i]), int(t[p+2*i+1])))) for i in range(ne)]; p += 2*ne
    nn = int(t[p]); p += 1; N = [tuple(sorted((int(t[p+2*i]), int(t[p+2*i+1])))) for i in range(nn)]
    return (kinds, tuple(xp), tuple(sorted(set(E))), tuple(sorted(set(N))))
want = {}
for l in open(os.path.join(ROOT, 'data', 'ku_worlds.txt')):
    if l.strip(): want[key_from_line(l)] = l
have = set()
for fn in sys.argv[1:]:
    d = json.load(gzip.open(fn, 'rt')) if fn.endswith('.gz') else json.load(open(fn))
    for rt in d['roots']:
        k, xp, E, N, T0 = rt['world']
        have.add((k, tuple(xp), tuple(sorted(set(tuple(sorted(e)) for e in E))), tuple(sorted(set(tuple(sorted(e)) for e in N)))))
miss = [k for k in want if k not in have]
extra = len(have - set(want))
print('universal-anchor worlds', len(want), 'covered', len(want) - len(miss), 'missing', len(miss), 'roots not in list', extra)
sys.exit(1 if miss else 0)
