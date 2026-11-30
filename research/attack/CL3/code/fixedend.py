"""Is the fixed-end rotation graph R_x(G') connected (Ham paths of G' = G - b ending at x, front backbites with
target in G')?  Random Dirac graphs G (delta >= n/2), random b, all x in N(b).  Also: is every Ham path of G'
ending at x in the same component as F_x/B_x for a Ham cycle C of G'?  Usage: fixedend.py n trials seed"""
import sys, random, itertools
n = int(sys.argv[1]); trials = int(sys.argv[2]); random.seed(int(sys.argv[3]))
def ham_paths_ending(adj, verts, x):
    # all Ham paths of the graph on verts ending at x, as tuples (front ... x)
    res = []
    others = [v for v in verts if v != x]
    def rec(path, used):
        if len(path) == len(verts):
            res.append(tuple(reversed(path))); return
        last = path[-1]
        for v in others:
            if v not in used and v in adj[last]:
                used.add(v); path.append(v); rec(path, used); path.pop(); used.discard(v)
    rec([x], {x})
    return res
def components(paths, adj):
    idx = {p: i for i, p in enumerate(paths)}
    par = list(range(len(paths)))
    def f(a):
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    for p in paths:
        w1 = p[0]
        for k in range(2, len(p)):
            if p[k] in adj[w1]:
                q = tuple(reversed(p[:k])) + p[k:]
                par[f(idx[p])] = f(idx[q])
    return len(set(f(i) for i in range(len(paths))))
bad = 0; tot = 0
for tr in range(trials):
    # random graph with delta >= n/2
    while True:
        adj = {v: set() for v in range(n)}
        p = random.uniform(0.5, 0.75)
        for i in range(n):
            for j in range(i + 1, n):
                if random.random() < p: adj[i].add(j); adj[j].add(i)
        if min(len(adj[v]) for v in range(n)) >= (n + 1) // 2: break
    b = random.randrange(n)
    verts = [v for v in range(n) if v != b]
    adjp = {v: adj[v] - {b} for v in verts}
    for x in adj[b]:
        paths = ham_paths_ending(adjp, verts, x)
        if not paths: continue
        c = components(paths, adjp); tot += 1
        if c > 1:
            bad += 1
            if bad <= 3: print('disconnected: b', b, 'x', x, 'components', c, 'paths', len(paths), 'edges', sorted((i, j) for i in adj for j in adj[i] if i < j))
print('n', n, 'pairs tested', tot, 'disconnected', bad)
