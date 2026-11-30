#!/usr/bin/env python3
"""Thorough (BL-bip) search for given instances: for every maximal biclique (I,J) and its sub-bicliques obtained by
dropping classes, try many random integer weightings (balanced sides) with the C greedies at several scales,
strict (MARG=1) then robust (MARG=2).  Prints the first successful base per instance."""
import sys, random, subprocess
import networkx as nx
import bipbase as BB

def try_bases(g6, m, bases, A0, marg):
    if not bases: return []
    inp = ''.join(f"{g6} {' '.join(map(str, m))} @ {' '.join(map(str, b))}\n" for b in bases)
    out = subprocess.run(['./greedies', '60', str(A0), str(marg)], input=inp, capture_output=True, text=True).stdout.splitlines()
    return [b for b, l in zip(bases, out) if ' | ' in l and '1' in l.split(' | ')[1]]

rng = random.Random(11)
for line in sys.stdin:
    t = line.split()
    if not t: continue
    g6 = t[0]; m = list(map(int, t[1:])); G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes()
    pairs = BB.maximal_pairs(G); bases = []
    for (I, J) in pairs:
        for rep in range(80):
            Is = [v for v in I if rng.random() < 0.8] or [rng.choice(I)]
            Js = [v for v in J if rng.random() < 0.8] or [rng.choice(J)]
            D = rng.choice([6, 8, 10, 12, 16])
            a = [rng.random() for _ in Is]; b = [rng.random() for _ in Js]
            ai = [max(0, round(D * x / sum(a))) for x in a]; bi = [max(0, round(D * x / sum(b))) for x in b]
            da = sum(ai) - sum(bi)
            if da > 0: bi[bi.index(max(bi))] += da
            elif da < 0: ai[ai.index(max(ai))] -= da
            w = [0] * h
            for v, x in zip(Is, ai): w[v] += x
            for v, x in zip(Js, bi): w[v] += x
            if sum(w) > 0: bases.append(w)
    found = None
    for (A0, marg) in [(1, 1), (2, 1), (3, 1), (3, 2), (5, 2)]:
        ok = try_bases(g6, m, bases, A0, marg)
        if ok: found = (A0, marg, ok[0]); break
    print(g6, m, 'successful bipartite base:', found, flush=True)
