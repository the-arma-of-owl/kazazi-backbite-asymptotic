import sys; sys.path.insert(0, '.')
from rbx import *
def ej_pairs(adj, C, S):
    m = len(C); pos = {v: i for i, v in enumerate(C)}
    out = []
    for x in C:
        if x not in S: continue
        for y in C:
            if y not in S or y == x: continue
            if C[(pos[x]+1) % m] == y: out.append((x, y, 'E0', None)); continue
            xp = C[(pos[x]+1) % m]; ym = C[(pos[y]-1) % m]
            u = y; found = []
            while u != x:
                up = C[(pos[u]+1) % m]
                if ym in adj[u] and xp in adj[up]: found.append(u)
                u = up
            if found: out.append((x, y, 'EJ', found))
    return out
g6, b, C = sys.argv[1], int(sys.argv[2]), [int(z) for z in sys.argv[3].split(',')]
n, adj = parse_g6(g6); S = adj[b]
print('S', sorted(S), 'runs', runs(C, S), 'T-degrees', {v: len(adj[v]) for v in C if v not in S})
for x, y, kind, found in ej_pairs(adj, C, S):
    print(kind, 'F_%d ~ B_%d' % (x, y), 'u in', found)
