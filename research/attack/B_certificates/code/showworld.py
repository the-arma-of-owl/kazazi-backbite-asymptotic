"""showworld.py file [line numbers...] : print worlds in item notation (X, X', E, N)."""
import sys
def parse(line):
    t = line.split('\t')[0].split(); r = int(t[0]); kinds = t[1]; xp = list(map(int, t[2:2+r])); p = 2 + r
    ne = int(t[p]); p += 1; E = [(int(t[p+2*i]), int(t[p+2*i+1])) for i in range(ne)]; p += 2*ne
    nn = int(t[p]); p += 1; N = [(int(t[p+2*i]), int(t[p+2*i+1])) for i in range(nn)]
    return kinds, xp, E, N
def name(kinds, i): return ('p%d' if kinds[i] == 'P' else 'S%d') % i
def show(line):
    kinds, xp, E, N = parse(line)
    X = ' '.join(name(kinds, i) for i in range(len(kinds)))
    Xp = ' '.join(name(kinds, s if s >= 0 else ~s) + ('' if s >= 0 or kinds[~s] == 'P' else '^R') for s in xp)
    return "X = (%s) | X' = (%s) | E = %s | N = %s" % (X, Xp, sorted(E), sorted(N))
L = open(sys.argv[1]).read().splitlines()
idx = [int(a) for a in sys.argv[2:]] or range(len(L))
for i in idx: print(i, show(L[i]))
