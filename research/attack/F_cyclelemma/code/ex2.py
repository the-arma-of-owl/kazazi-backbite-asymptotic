import sys; sys.path.insert(0, '.')
from rbx import *
def analyze(g6, b, verbose=True):
    n, adj = parse_g6(g6)
    allp = ham_paths_ending(adj, n, b); idx = {P: i for i, P in enumerate(allp)}
    iscyc = [P[0] in adj[P[-2]] for P in allp]
    S = adj[b]
    # union-find over cycle-cut paths using moves among cycle-cuts only
    par = list(range(len(allp)))
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for i, P in enumerate(allp):
        if not iscyc[i]: continue
        for Q, k in moves(P, adj):
            j = idx[Q]
            if iscyc[j]: par[f(i)] = f(j)
    comps = collections.Counter(f(i) for i in range(len(allp)) if iscyc[i])
    if verbose: print(g6, 'b', b, 'paths', len(allp), 'cycle-cuts', sum(iscyc), 'Psi1 comps', len(comps), sorted(comps.values(), reverse=True)[:10])
    return len(comps)
if __name__ == '__main__':
    analyze('IZVYTEVio', 2)
    for g6, b in [('I|O[lxMYg', 6), ('IjwuKstbg', 7), ('IEfnVof[g', 1)]:
        analyze(g6, b)
