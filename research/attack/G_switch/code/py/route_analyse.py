#!/usr/bin/env python3
import sys, subprocess, os
sys.path.insert(0, '/home/user/matematik/kazazi/attack/G_switch/code/py')
from hc import parse_g6
g, Qs, k = sys.argv[1], sys.argv[2], int(sys.argv[3])
out = subprocess.run(['/home/user/matematik/kazazi/attack/G_switch/code/pairdist', g, Qs, str(k), '2', '2'],
                     env=dict(os.environ, ROUTE='1'), capture_output=True, text=True).stdout
n, E = parse_g6(g)
deg = [sum(1 for e in E if v in e) for v in range(n)]
Q = [int(x) for x in Qs.split(',')]
Qp = Q[:k][::-1] + Q[k:]
a, b, c, d = Q[0], Q[-1], Q[k-1], Q[k]
print("a=%d b=%d c=%d d=%d  deg a%d b%d c%d d%d (n/2=%d); high-degree:" % (a, b, c, d, deg[a], deg[b], deg[c], deg[d], n//2), [v for v in range(n) if deg[v] > n//2 + 1])
cyc = [[int(x) for x in line.split('[')[0].split()] for line in out.splitlines() if line.startswith('  ')]
def E_(cy): return {frozenset((cy[i], cy[(i+1) % len(cy)])) for i in range(len(cy))}
def Ep(p): return {frozenset((p[i], p[i+1])) for i in range(len(p)-1)}
QE, QpE = Ep(Q), Ep(Qp)
for i, cy in enumerate(cyc):
    print("C%d" % i, cy, " |C∩Q|=%d |C∩Q'|=%d" % (len(E_(cy) & QE), len(E_(cy) & QpE)))
for i in range(len(cyc)-1):
    A, B = E_(cyc[i]), E_(cyc[i+1])
    print("  step %d: removed %s added %s" % (i+1, sorted(tuple(sorted(e)) for e in A-B), sorted(tuple(sorted(e)) for e in B-A)))
print(out.splitlines()[-1])
