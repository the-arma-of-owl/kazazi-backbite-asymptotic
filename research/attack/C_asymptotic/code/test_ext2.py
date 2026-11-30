#!/usr/bin/env python3
"""Tests of the WEAK closure extension lemma (Lemma 3_b''):
  if R_c(H') connected (nonempty) for every spanning supergraph H' of H, |N(v)| >= h/2 + 1 (N(v) subset V(H)),
  and (E0) H has a Ham path ending at c whose first vertex lies in N(v),
  then R_c(G') is connected for every spanning supergraph G' of G = H + v.
H = P_h^2 (+ random extra edges, possibly none), c = an end vertex of the P^2 (Posa-good => hypothesis holds).
NO condition on delta(H).  mode 'control': same but with |N(v)| = ceil(h/2) (E1' violated) to see failures."""
import sys, random, subprocess
sys.path.insert(0, '.')
from test_ext import rbc_batch, mkgraph, p2edges, degs, supergraphs

def has_E0(h, E, c, Nv):
    adj = {i: set() for i in range(h)}
    for e in E:
        a, b = tuple(e); adj[a].add(b); adj[b].add(a)
    found = False
    def rec(x, used, cnt):
        nonlocal found
        if found: return
        if cnt == h:
            if x in Nv: found = True
            return
        for w in adj[x]:
            if not used >> w & 1: rec(w, used | 1 << w, cnt + 1)
    rec(c, 1 << c, 1)          # path built from c backwards; its last vertex = the front
    return found

def run(T, seed, mode):
    rng = random.Random(seed); fails = 0; tested = 0; sparse = 0; skippedE0 = 0
    items = []; meta = []
    for t in range(T):
        h = rng.choice([6, 7, 8, 9]); q = rng.choice([0.0, 0.0, 0.05, 0.1, 0.2])
        perm = list(range(h)); rng.shuffle(perm); c = perm[0]
        E = p2edges(h, perm)
        for i in range(h):
            for j in range(i + 1, h):
                if rng.random() < q: E.add(frozenset((i, j)))
        if mode == 'control': d = (h + 1) // 2
        elif mode == 'control2': d = rng.choice([2, 3])
        else: d = rng.randint((h + 3) // 2, h)          # d >= h/2 + 1  <=>  d >= ceil((h+2)/2)
        Nv = set(rng.sample(range(h), d))
        if not has_E0(h, E, c, Nv): skippedE0 += 1; continue
        G = set(E) | {frozenset((h, x)) for x in Nv}
        n = h + 1
        for Gp in supergraphs(n, G, rng, 6, rng.choice([0.05, 0.15, 0.4])):
            items.append((mkgraph(n, Gp), c)); meta.append((n, min(degs(h, E)), d, min(degs(n, Gp))))
    res = rbc_batch(items)
    for (g, c), m, r in zip(items, meta, res):
        if r is None: continue
        tested += 1
        if 2 * m[3] < m[0]: sparse += 1
        if r[0] == 0 or r[1] != 1:
            fails += 1
            if fails <= 10: print("FAIL", g, c, "n,deltaH,d,deltaG'=", m, "paths,comps=", r)
    print(f"mode={mode} seed={seed}: tested {tested} pairs ({sparse} with delta(G')<n/2), skipped(E0) {skippedE0}, failures={fails}")

if __name__ == '__main__':
    run(int(sys.argv[2]), int(sys.argv[3]), sys.argv[1])
