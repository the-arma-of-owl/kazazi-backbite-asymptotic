#!/usr/bin/env python3
"""Sanity check on the actual UNWEIGHTED graph F_s (every class = one vertex, star bases at single vertices):
lift the part-level traps to vertex level and verify them with exact LP certificates (verify_trap.verify with
all part sizes 1), for every vertex as centre.  Also run a randomized search from every centre."""
import sys, random
import networkx as nx
import verify_trap as V

def build_unweighted(s):
    parts = {}; n = 0
    def add(name, size):
        nonlocal n
        parts[name] = list(range(n, n + size)); n += size
    for l in range(s): add(('K', l), 2)
    add('P', 3 * s - 1); add('Q', 3 * s - 1); add('Z', 5 * s - 3); add('L1', s - 1); add('L2', s - 1)
    G = nx.Graph(); G.add_nodes_from(range(n))
    def comp(A, B):
        for a in parts[A]:
            for b in parts[B]: G.add_edge(a, b)
    for l in range(s):
        for l2 in range(l + 1, s): comp(('K', l), ('K', l2))
        comp(('K', l), 'P'); comp(('K', l), 'Q')
    comp('Z', 'P'); comp('Z', 'Q'); comp('L1', 'Z'); comp('L1', 'P'); comp('L2', 'Z'); comp('L2', 'Q')
    return G, parts, n

def rows_for(parts, n, spec):
    """spec: list of (coef dict over part names) for w-rows, or ('m', dict) for margin rows."""
    out_w = []; out_m = []
    for kind, d in spec:
        v = [0] * n
        for name, c in d.items():
            for x in parts[name]: v[x] = c
        if kind == 'w': out_w.append(v)
        else:
            # margin row: sum_k d_k m_k ; for a part (twin class) use ONE representative vertex
            v2 = [0] * n
            for name, c in d.items(): v2[parts[name][0]] = c
            out_m.append(v2)
    return out_w, out_m

if __name__ == '__main__':
    s = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    G, parts, n = build_unweighted(s)
    g6 = nx.to_graph6_bytes(G, header=False).decode().strip(); m = [1] * n
    print('n =', n, 'degrees', sorted(set(d for _, d in G.degree())))
    Knames = [('K', l) for l in range(s)]
    allK = {k: 1 for k in Knames}
    # trap 1: C = K, X = P u Q   (centres in Z, L1, L2)
    t1 = [('w', {k: 1 for k in Knames})] + [('w', {'P': 1, 'Q': 1, **{x: -1 for x in ['Z', 'L1', 'L2'] + Knames}})]
    # note: 2 w(X) - |w| <= 0 with X = P u Q  ->  coefficients +1 on X, -1 elsewhere
    t2 = [('w', {'Z': 1}), ('w', {'L1': 1}), ('w', {'L2': 1}), ('w', {'P': 1, 'Q': 1, **{x: -1 for x in ['Z', 'L1', 'L2'] + Knames}})]
    t3 = [('w', {'L2': 1}), ('m', {'L2': 1, 'Z': 1}), ('m', {'L2': 1, 'Q': 1})]
    t4 = [('w', {'L1': 1}), ('m', {'L1': 1, 'Z': 1}), ('m', {'L1': 1, 'P': 1})]
    ok = True
    for spec, cents, name in [(t1, parts['Z'] + parts['L1'] + parts['L2'], 'OB C=K'),
                              (t2, [x for k in Knames for x in parts[k]], 'OB C=Z+L1+L2'),
                              (t3, parts['P'], 'pair L2;(Z,Q)'), (t4, parts['Q'], 'pair L1;(Z,P)')]:
        rw, rm = rows_for(parts, n, spec)
        ok &= V.verify(g6, m, cents, rw, rm, name)
    print('all', n, 'centres covered and all traps verified on the unweighted graph:', ok)
    # randomized search
    rng = random.Random(0); nbr = [sorted(G[i]) for i in range(n)]; reached = False
    for a in range(n):
        for rep in range(20):
            A0 = rng.choice([1, 2, 3]); w = [0] * n
            for b in nbr[a]: w[b] = A0
            w[a] = A0 * len(nbr[a])
            for step in range(60 * n):
                tot = sum(w); mg = [2 * sum(w[b] for b in nbr[i]) - tot for i in range(n)]
                pos = [i for i in range(n) if mg[i] >= 2]
                if len(pos) == n: reached = True; break
                if not pos: break
                c = rng.choice(pos); w[c] += 1
    print('randomized search reached a typical state from some centre:', reached)
