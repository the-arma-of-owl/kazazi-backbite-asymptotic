#!/usr/bin/env python3
"""Heuristic schedule search for weighted (BL-star): H (graph6), part sizes m, centre a.
State: integer part weights.  Feed part j allowed iff 2 w(N(j)) >= |w| + MARG.  Greedy on total deficit
(sum over parts of max(0, |w|+MARG - 2w(N(k)))) with random tie-breaks/noise and restarts.
Returns the schedule (list of fed parts) on success."""
import sys, random
import networkx as nx

def run(nbr, h, m, a, A0, MARG, rng, cap, noise, lookahead=False):
    w = [0] * h
    for b in nbr[a]: w[b] = A0 * m[b]
    w[a] = A0 * sum(m[b] for b in nbr[a])
    tot = sum(w); Nw = [sum(w[b] for b in nbr[i]) for i in range(h)]
    sched = []
    adjset = [set(x) for x in nbr]
    while tot <= cap:
        add = [2 * Nw[i] >= tot + MARG for i in range(h)]
        if all(add): return sched, w
        cand = [i for i in range(h) if add[i]]
        if not cand: return None, w
        if rng.random() < noise:
            c = rng.choice(cand)
        else:
            best = None
            for c0 in cand:
                d = 0
                for j in range(h):
                    nj = Nw[j] + (1 if c0 in adjset[j] else 0)
                    d += max(0, tot + 1 + MARG - 2 * nj) * (1.0 / m[j] if False else 1.0)
                key = (d, rng.random())
                if best is None or key < best[0]: best = (key, c0)
            c = best[1]
        w[c] += 1; tot += 1; sched.append(c)
        for j in nbr[c]: Nw[j] += 1
    return None, w

def search(g6, m, a, A0s=(1, 2, 3, 4), MARG=1, reps=30, capf=12, seed=1):
    G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes(); nbr = [sorted(G[i]) for i in range(h)]
    rng = random.Random(seed)
    for A0 in A0s:
        for rep in range(reps):
            s, w = run(nbr, h, m, a, A0, MARG, rng, capf * sum(m) * A0, 0.0 if rep == 0 else 0.1 + 0.3 * rng.random())
            if s is not None: return A0, s, w
    return None

if __name__ == '__main__':
    g6 = sys.argv[1]; m = list(map(int, sys.argv[2].split(','))); MARG = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes()
    for a in range(h):
        r = search(g6, m, a, MARG=MARG)
        if r: print('centre', a, 'A0', r[0], 'len', len(r[1]), 'final', r[2])
        else: print('centre', a, 'NOT FOUND')
