#!/usr/bin/env python3
"""For each graph: number of 2-isolated Hamiltonian cycles and the min/max number of
3-switch neighbours among them."""
import sys
sys.path.insert(0, '/home/user/matematik/kazazi/attack/G_switch/code/py')
from hc import parse_g6, ham_cycles, edges_of_cycle
for line in sys.stdin:
    t = line.split()
    if not t or t[0] == 'SUMMARY': continue
    g = t[1] if t[0] in ('D2', 'G') else t[0]
    n, E = parse_g6(g)
    cyc, adj = ham_cycles(n, E)
    es = [edges_of_cycle(c) for c in cyc]
    N = len(es)
    deg2 = [0]*N; deg3 = [0]*N
    for i in range(N):
        for j in range(i+1, N):
            d = len(es[i] ^ es[j])
            if d <= 4: deg2[i] += 1; deg2[j] += 1
            if d <= 6: deg3[i] += 1; deg3[j] += 1
    iso = [i for i in range(N) if deg2[i] == 0]
    if iso:
        print(g, "n=%d N=%d 2-isolated=%d min3deg=%d max3deg=%d" % (n, N, len(iso), min(deg3[i] for i in iso), max(deg3[i] for i in iso)))
    else:
        print(g, "n=%d N=%d 2-isolated=0 min2deg=%d min3deg=%d" % (n, N, min(deg2), min(deg3)))
