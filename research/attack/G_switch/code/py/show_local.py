#!/usr/bin/env python3
import sys
sys.path.insert(0, '/home/user/matematik/kazazi/attack/G_switch/code/py')
from hc import *
g6 = sys.argv[1]; Q = tuple(int(x) for x in sys.argv[2].split(',')); target = int(sys.argv[3])
n, E = parse_g6(g6)
cyc, adj = ham_cycles(n, E)
es, nb = switch_graph(cyc, 3)
idx = {e: i for i, e in enumerate(es)}
k = Q.index(target)
Qp = tuple(reversed(Q[:k])) + Q[k:]
print("Q =", Q, " Q' =", Qp)
KQ = K(Q, adj, idx); KQp = K(Qp, adj, idx)
print("K(Q):", [cyc[i] for i in KQ]); print("K(Q'):", [cyc[i] for i in KQp])
p = bfs_path(nb, KQ, KQp)
print("shortest 3-switch path length", len(p)-1)
for i in p:
    print("  ", cyc[i])
for s, t in zip(p, p[1:]):
    print("   diff: removed", sorted(tuple(sorted(e)) for e in es[s]-es[t]), "added", sorted(tuple(sorted(e)) for e in es[t]-es[s]))
