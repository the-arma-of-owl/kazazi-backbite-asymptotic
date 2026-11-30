#!/usr/bin/env python3
"""For an instance (H, m): for every maximal biclique (I, J), try to certify that EVERY bipartite base on (I, J)
fails: find one trap (OB-type via closure, or generated) containing all vertices (e_i+e_j)/2 of the base polytope.
Prints per biclique: 'TRAPPED (how)' or 'OPEN'."""
import sys, itertools, io, contextlib
import networkx as nx
import verify_trap as V, trapgen as TG, certify2 as C2, bipbase as BB

def closure_core(G, S):
    h = G.number_of_nodes(); C = set(range(h)) - set(S); ch = True
    while ch:
        ch = False
        for k in list(C):
            X = [v for v in G[k] if v not in C]
            if any(G.has_edge(x, y) for i, x in enumerate(X) for y in X[i + 1:]): C.discard(k); ch = True
    return C

def check(g6, m):
    G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes(); res = {}
    for (I, J) in BB.maximal_pairs(G):
        Cob = closure_core(G, set(I) | set(J))
        if Cob: res[(I, J)] = ('OB', sorted(Cob)); continue
        verts = []
        for i in I:
            for j in J:
                w = [0] * h; w[i] += 1; w[j] += 1; verts.append(w)
        cen = [0] * h
        for i in I: cen[i] += len(J)
        for j in J: cen[j] += len(I)
        ever = C2.explore(G, cen, reps=600)
        if ever is None: res[(I, J)] = 'CENTROID_REACHES_TYPICAL'; continue
        Cset = sorted(set(range(h)) - ever - set(I) - set(J))
        found = None
        for k in range(len(Cset), 0, -1):
            for Cs in itertools.combinations(Cset, k):
                rows = TG.trapgen_multi(g6, m, verts, list(Cs))
                if rows is None: continue
                f = io.StringIO(); okall = True
                with contextlib.redirect_stdout(f):
                    for w in verts:
                        okall &= V.verify_start(g6, m, w, rows, 'bip')
                if okall: found = ('GEN', list(Cs), len(rows)); break
            if found: break
        res[(I, J)] = found if found else 'OPEN'
    return res

if __name__ == '__main__':
    g6 = sys.argv[1]; m = list(map(int, sys.argv[2].split(',')))
    res = check(g6, m)
    for k, v in res.items(): print(k, v)
    print('ALL BICLIQUES TRAPPED' if all(isinstance(v, tuple) for v in res.values()) else 'some biclique open')
