"""Generalized local join graph H_J on S for cycle C.
Lemma J: x,y in S, W = (x+ .. y-) nonempty arc, P = (y .. x) other arc.
If exists u in P\{x} (u in [y, x-]) with y- ~ u and x+ ~ u+, then F_x ~ B_y.
Mirror (orientation reversed) also. Plus F_x ~ B_x always, consecutive S-vertices joined."""
import sys; sys.path.insert(0, '.')
from rbx import *
def HJ_components(adj, C, S, use_mirror=True, verbose=False):
    m = len(C); pos = {v: i for i, v in enumerate(C)}
    # nodes: 'F',x and 'B',x ; F_x ~ B_x always
    par = {}
    def f(a):
        par.setdefault(a, a)
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    def un(a, b): par[f(a)] = f(b)
    Sl = [v for v in C if v in S]
    for x in Sl: un(('F', x), ('B', x))
    for orient in ([1, -1] if use_mirror else [1]):
        nxt = lambda v: C[(pos[v] + orient) % m]
        prv = lambda v: C[(pos[v] - orient) % m]
        F = 'F' if orient == 1 else 'B'; Bk = 'B' if orient == 1 else 'F'
        for x in Sl:
            for y in Sl:
                if x == y: continue
                if nxt(x) == y:  # W empty: consecutive -> F_x ~ B_y by reversal
                    un((F, x), (Bk, y)); continue
                xp = nxt(x); ym = prv(y)
                u = y
                while u != x:
                    up = nxt(u)
                    if ym in adj[u] and xp in adj[up]:
                        un((F, x), (Bk, y)); break
                    u = up
    roots = {f(('F', x)) for x in Sl}
    return len(roots)
if __name__ == '__main__':
    n, adj = parse_g6('IZVYTEVio'); b = 2
    C = [0,7,9,6,4,1,3,5,8]
    print('HJ comps', HJ_components(adj, C, adj[b]))
