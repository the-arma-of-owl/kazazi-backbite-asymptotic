"""Coverage of the 4486 universal-anchor worlds (data/ku_n18.txt) by certificate roots."""
import sys, json
B = '/home/user/matematik/kazazi/attack/B_certificates'
def key_from_line(l):
    t = l.split(); r = int(t[0]); kinds = t[1]; xp = list(map(int, t[2:2+r])); p = 2 + r
    ne = int(t[p]); p += 1; E = [tuple(sorted((int(t[p+2*i]), int(t[p+2*i+1])))) for i in range(ne)]; p += 2*ne
    nn = int(t[p]); p += 1; N = [tuple(sorted((int(t[p+2*i]), int(t[p+2*i+1])))) for i in range(nn)]; p += 2*nn
    return (kinds, tuple(xp), tuple(sorted(set(E))), tuple(sorted(set(N))))
want = {}
for l in open(B + '/data/ku_n18.txt'):
    if l.strip(): want[key_from_line(l)] = l
have = set()
for fn in sys.argv[1:]:
    if fn.endswith('.gz'):
        import gzip; d = json.load(gzip.open(fn, 'rt')); 
    else:
      try: d = json.load(open(fn))
      except Exception:
        s = open(fn).read(); d = json.loads(s[:s.rfind('},{"idx"')+1] + '],"fails":[]}')
    for rt in d['roots']:
        k, xp, E, N, T0 = rt['world']
        have.add((k, tuple(xp), tuple(sorted(set(tuple(sorted(e)) for e in E))), tuple(sorted(set(tuple(sorted(e)) for e in N)))))
miss = [k for k in want if k not in have]
print('universal-anchor worlds', len(want), 'covered', len(want) - len(miss), 'missing', len(miss))
open(B + '/data/ku_missing.txt', 'w').write(''.join(want[k] for k in miss))
