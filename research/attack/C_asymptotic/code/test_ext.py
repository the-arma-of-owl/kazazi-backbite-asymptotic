#!/usr/bin/env python3
"""End-to-end tests of the closure vertex-extension lemma (Lemma 3_b, fixed old anchor c):
  if R_c(H') is connected for EVERY spanning supergraph H' of H, and v has N(v) subset V(H) with
  (E1) |N(v)| >= (h+3)/2,  (E2) delta(H) + |N(v)| >= h+3,
  then R_c(G') is connected for every spanning supergraph G' of G = H + v.
Hypothesis is guaranteed by taking H >= P_h^2 spanning with c an end vertex (c Posa-good in P_h^2,
checked exhaustively by pgood for h<=10).  We test G and many supergraphs G' with rbc (exact).
Mode 'grow': iterate the extension several times from P_6^2 (tests repeated application)."""
import sys, random, subprocess
sys.path.insert(0, '.')
from gtools import g6

def rbc_batch(items):
    inp = ''.join(f'{g} {c}\n' for g, c in items)
    out = subprocess.run(['./rbc', '3000000'], input=inp, capture_output=True, text=True).stdout.strip().split('\n')
    res = []
    for line in out:
        p = line.split()
        if len(p) < 4: res.append(None); continue
        res.append((int(p[2].split('=')[1]), int(p[3].split('=')[1])))
    return res

def mkgraph(n, E):
    return g6(n, list(E))

def p2edges(h, perm):
    E = set()
    for i in range(h - 1): E.add(frozenset((perm[i], perm[i + 1])))
    for i in range(h - 2): E.add(frozenset((perm[i], perm[i + 2])))
    return E

def degs(n, E):
    d = [0] * n
    for e in E:
        a, b = tuple(e); d[a] += 1; d[b] += 1
    return d

def supergraphs(n, E, rng, count, p):
    non = [frozenset((i, j)) for i in range(n) for j in range(i + 1, n) if frozenset((i, j)) not in E]
    out = [set(E)]
    for e in non[:]:
        out.append(set(E) | {e})          # all single-edge supergraphs
    for _ in range(count):
        out.append(set(E) | {e for e in non if rng.random() < p})
    return out

def trial_one(rng, h, q):
    perm = list(range(h)); rng.shuffle(perm)       # c = perm[0] is an end of the P^2
    E = p2edges(h, perm)
    for i in range(h):
        for j in range(i + 1, h):
            if rng.random() < q: E.add(frozenset((i, j)))
    while min(degs(h, E)) < 3:
        dd = degs(h, E); x = dd.index(min(dd)); y = rng.choice([z for z in range(h) if z != x])
        E.add(frozenset((x, y)))
    dH = degs(h, E); dmin = min(dH)
    dlo = max((h + 4) // 2, h + 3 - dmin)        # (E1): d >= ceil((h+3)/2); (E2): d >= h+3-delta
    if dlo > h: return None
    d = rng.randint(dlo, h)
    Nv = rng.sample(range(h), d)
    G = set(E) | {frozenset((h, x)) for x in Nv}
    c = perm[0]
    return h + 1, G, c, dmin, d

def run_trials(T, seed):
    rng = random.Random(seed); fails = 0; tested = 0; nondirac = 0
    items = []; meta = []
    for t in range(T):
        h = rng.choice([6, 7, 8, 9]); q = rng.choice([0.0, 0.05, 0.1, 0.2, 0.35])
        r = trial_one(rng, h, q)
        if r is None: continue
        n, G, c, dmin, d = r
        for Gp in supergraphs(n, G, rng, 6, rng.choice([0.05, 0.15, 0.4])):
            items.append((mkgraph(n, Gp), c)); meta.append((n, dmin, d, min(degs(n, Gp))))
    res = rbc_batch(items)
    for (g, c), m, r in zip(items, meta, res):
        if r is None: continue
        tested += 1
        if m[3] * 2 < m[0]: nondirac += 1
        if r[0] == 0 or r[1] != 1:
            fails += 1; print("FAIL", g, c, m, r)
    print(f"seed={seed}: tested {tested} (G',c) pairs, of which {nondirac} have delta(G') < n/2; failures={fails}")

def grow(T, seed, steps=4):
    rng = random.Random(seed); fails = 0; tested = 0; nondirac = 0
    items = []; meta = []
    for t in range(T):
        h = 6; perm = list(range(h)); rng.shuffle(perm); c = perm[0]
        E = p2edges(h, perm); n = h
        for s in range(steps):
            dH = degs(n, E); dmin = min(dH)
            dlo = max((n + 4) // 2, n + 3 - dmin)
            if dlo > n:   # make room by adding random edges to H (keeps the hypothesis: supergraph)
                for _ in range(n):
                    a, b = rng.sample(range(n), 2); E.add(frozenset((a, b)))
                dH = degs(n, E); dmin = min(dH); dlo = max((n + 4) // 2, n + 3 - dmin)
                if dlo > n: break
            d = rng.randint(dlo, n)
            Nv = rng.sample(range(n), d)
            E = set(E) | {frozenset((n, x)) for x in Nv}; n += 1
        for Gp in supergraphs(n, E, rng, 4, rng.choice([0.05, 0.2])):
            items.append((mkgraph(n, Gp), c)); meta.append((n, min(degs(n, Gp))))
    res = rbc_batch(items)
    for (g, c), m, r in zip(items, meta, res):
        if r is None: continue
        tested += 1
        if 2 * m[1] < m[0]: nondirac += 1
        if r[0] == 0 or r[1] != 1:
            fails += 1; print("FAIL(grow)", g, c, m, r)
    print(f"grow seed={seed}: tested {tested} pairs (final n=10), {nondirac} with delta < n/2; failures={fails}")

if __name__ == '__main__':
    mode = sys.argv[1]; T = int(sys.argv[2]); seed = int(sys.argv[3])
    if mode == 'one': run_trials(T, seed)
    else: grow(T, seed)
