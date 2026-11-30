#!/usr/bin/env python3
"""Certify failing starts (stars or arbitrary start vectors) with OB traps, pair traps, or generated traps.
For a start w0: guess C = classes never positive in random exploration; try OB (if w0 inside), trapgen.
Usage as module: certify_start(g6, m, w0) -> description or None."""
import sys, random, io, contextlib
import networkx as nx
import verify_trap as V
import trapgen as TG
import certify as C1

def explore(G, w0, reps=1500, steps=300, seed=1):
    h = G.number_of_nodes(); nbr = [sorted(G[i]) for i in range(h)]; rng = random.Random(seed); ever = set()
    for rep in range(reps):
        w = list(w0); sc = rng.choice([1, 2, 3]); w = [x * sc for x in w]
        for _ in range(steps):
            tot = sum(w); mg = [2 * sum(w[b] for b in nbr[i]) - tot for i in range(h)]
            pos = [i for i in range(h) if mg[i] >= 1]; ever |= set(pos)
            if len(pos) == h: return None  # typical reached
            if not pos: break
            c = rng.choice(pos) if rng.random() < 0.5 else max(pos, key=lambda i: (mg[i], rng.random()))
            w[c] += 1
    return ever

def gen_trap(g6, m, w0, Cset):
    G, h, A, M = V.setup(g6, m)
    rows = TG.trapgen_start(g6, m, w0, sorted(Cset))
    return rows

def certify_start(g6, m, w0, quiet=True):
    G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes()
    ever = explore(G, w0)
    if ever is None: return 'REACHES_TYPICAL'
    Cset = set(range(h)) - ever - {i for i in range(h) if w0[i] > 0}
    if not Cset: return None
    import itertools
    subsets = [tuple(sorted(Cset))] + [c for k in range(1, min(len(Cset), 3) + 1) for c in itertools.combinations(sorted(Cset), k)]
    for Cs in dict.fromkeys(subsets):
        rows = TG.trapgen_start(g6, m, w0, list(Cs))
        if rows is None: continue
        f = io.StringIO()
        with contextlib.redirect_stdout(f): ok = V.verify_start(g6, m, w0, rows, f'gen C={list(Cs)}')
        if ok: return ('GEN', list(Cs), len(rows))
    return None

if __name__ == '__main__':
    tot = 0; full = 0
    for line in sys.stdin:
        t = line.split()
        if not t: continue
        g6 = t[0]; m = list(map(int, t[1:])); G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes()
        G_, h_, A, M = V.setup(g6, m); how = {}
        for a in range(h):
            w0 = V.star(A, m, a)
            Cob = C1.ob_core(G, a)
            if Cob: how[a] = ('OB', sorted(Cob)); continue
            how[a] = certify_start(g6, m, w0)
        allt = all(isinstance(v, tuple) for v in how.values())
        tot += 1; full += allt
        r = sum(m); d = min(sum(m[b] for b in G[a]) for a in range(h))
        print(g6, m, 'eps=%.4f' % (d / r - 0.5), 'ALL TRAPPED' if allt else 'not all certified', how, flush=True)
    print('instances', tot, 'all centres certified trapped', full)
