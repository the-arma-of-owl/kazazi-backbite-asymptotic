#!/usr/bin/env python3
"""Robust (BL-bip) search with explicit base vectors and the v0 condition of Lemma KB.
Base alpha+beta on a biclique (I,J) (I complete to J), |alpha| = |beta|.  Rule: feed j iff 2w(N(j)) >= |w| + 2.
v0 condition: some class l adjacent to every class of supp(alpha) and to some class of supp(beta), or the same with
alpha, beta swapped.  Candidates: mu-proportional / LP / random weights on maximal bicliques and on sub-bicliques
(one class dropped).  Scales A0 in (3, 5, 8) with the C greedies (strategies 0..3)."""
import sys, random, subprocess
import numpy as np
import networkx as nx
import bipbase as BB

def v0_ok(G, w, I, J):
    sa = [v for v in I if w[v] > 0]; sb = [v for v in J if w[v] > 0]
    h = G.number_of_nodes()
    for (X, Y) in ((sa, sb), (sb, sa)):
        for l in range(h):
            if all(G.has_edge(l, x) for x in X) and any(G.has_edge(l, y) for y in Y): return True
    return False

def cands_for(G, m, I, J, rng):
    h = G.number_of_nodes(); A = nx.to_numpy_array(G, nodelist=range(h)); mu = np.array(m, float) / sum(m)
    out = []
    def norm(I_, J_, a, b):
        w = np.zeros(h); w[list(I_)] = a / a.sum() / 2; w[list(J_)] = b / b.sum() / 2; return w
    subs = [(I, J)] + [(tuple(x for x in I if x != d), J) for d in I if len(I) > 1] + [(I, tuple(x for x in J if x != d)) for d in J if len(J) > 1]
    for (I_, J_) in subs:
        out.append((I_, J_, norm(I_, J_, mu[list(I_)], mu[list(J_)])))
        wl, tl = BB.lp_base(A, m, I_, J_)
        if wl is not None: out.append((I_, J_, wl))
        for _ in range(4):
            out.append((I_, J_, norm(I_, J_, np.array([rng.random() + .05 for _ in I_]), np.array([rng.random() + .05 for _ in J_]))))
    return out

def to_int(w, I, J, D):
    s = [int(round(x * D)) for x in w]
    d = sum(s[v] for v in I) - sum(s[v] for v in J)
    if d > 0: s[max(J, key=lambda v: s[v])] += d
    elif d < 0: s[max(I, key=lambda v: s[v])] -= d
    return s

rng = random.Random(17)
tot = found_any = found_v0 = 0
for line in sys.stdin:
    t = line.split()
    if not t: continue
    g6 = t[0]; m = list(map(int, t[1:])); G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes()
    bases = []
    for (I, J) in BB.maximal_pairs(G):
        for (I_, J_, w) in cands_for(G, m, I, J, rng):
            for D in (24, 60):
                s = to_int(w, I_, J_, D)
                if min(s) < 0 or sum(s) == 0: continue
                bases.append((I_, J_, s))
    res = None; res_any = None
    for A0 in (3, 5, 8):
        inp = ''.join(f"{g6} {' '.join(map(str, m))} @ {' '.join(map(str, s))}\n" for (_, _, s) in bases)
        out = subprocess.run(['./greedies', '60', str(A0), '2'], input=inp, capture_output=True, text=True).stdout.splitlines()
        for (I_, J_, s), l in zip(bases, out):
            if ' | ' in l and '1' in l.split(' | ')[1]:
                if res_any is None: res_any = (A0, I_, J_, s)
                if v0_ok(G, s, I_, J_): res = (A0, I_, J_, s); break
        if res: break
    tot += 1; found_any += res_any is not None; found_v0 += res is not None
    print(g6, m, 'robust base with v0:', res, '| any robust base:', res_any if res is None else 'same', flush=True)
print(f'instances={tot} robust_base_found={found_any} with_v0_condition={found_v0}')
