import sys; sys.path.insert(0, '.')
from rbx import *
n, adj = parse_g6('IZVYTEVio'); b = 2
C = [0,7,9,6,4,1,3,5,8]; S = adj[b]
print('n', n, 'degrees', [len(a) for a in adj])
print('adj', [sorted(a) for a in adj])
print('S=N(b)', sorted(S), 'runs', runs(C, S))
F, B = cyc_paths(C, adj, b, S)
src = F[0]; tgt = {F[1]: 'F1'}
dist, par, hit = bfs(adj, src, n, b, None)
print('component size', len(dist), 'total paths', len(ham_paths_ending(adj, n, b)))
for x in sorted(S): print('x', x, 'd(F_x)', dist[F[x]], 'd(B_x)', dist[B[x]])
# shortest path to run {1,3}
best = min([F[1], B[1], F[3], B[3]], key=lambda P: dist[P])
path = []; P = best
while P is not None: path.append(P); P = par[P]
path.reverse()
def iscyc(P): return P[0] in adj[P[-2]]
for P in path: print(P, 'front', P[0], 'inS' if P[0] in S else 'inT', 'cyc' if iscyc(P) else '')
