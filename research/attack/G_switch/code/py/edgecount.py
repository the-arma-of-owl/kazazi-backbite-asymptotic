import sys
sys.path.insert(0, '/home/user/matematik/kazazi/attack/G_switch/code/py')
from hc import parse_g6
from collections import Counter
c = Counter()
for line in sys.stdin:
    t = line.split()
    if not t or t[0] == 'SUMMARY': continue
    g = t[1] if t[0] in ('D2', 'G') else t[0]
    n, E = parse_g6(g)
    deg = [0]*n
    for e in E:
        for v in e: deg[v] += 1
    c[(len(E), min(deg))] += 1
for k in sorted(c): print("m=%d mindeg=%d: %d" % (k[0], k[1], c[k]))
