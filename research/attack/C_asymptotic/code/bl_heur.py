#!/usr/bin/env python3
"""Heuristic search for (BL-star) schedules on larger reduced graphs F (robust rule: class j may be fed iff
2 w(N(j)) >= |w| + 2; goal: every class feedable).  Greedy on total deficit with random tie-breaks and
random restarts, from the star base at each centre (scale A).  Reports, per graph, the centres for which a
schedule was found."""
import sys, random
import networkx as nx

def run(adj, n, centre, A, rng, cap, noise):
    w = [0] * n; w[centre] = A * len(adj[centre])
    for j in adj[centre]: w[j] += A
    tot = sum(w)
    Nw = [sum(w[j] for j in adj[i]) for i in range(n)]
    while tot <= cap:
        add = [2 * Nw[i] >= tot + 2 for i in range(n)]
        if all(add): return True
        cand = [i for i in range(n) if add[i]]
        if not cand: return False
        if rng.random() < noise:
            c = rng.choice(cand)
        else:
            best = None
            for c0 in cand:
                # deficit after feeding c0
                d = 0
                for j in range(n):
                    nj = Nw[j] + (1 if c0 in adjset[j] else 0)
                    d += max(0, tot + 1 + 2 - 2 * nj)
                key = (d, rng.random())
                if best is None or key < best[0]: best = (key, c0)
            c = best[1]
        w[c] += 1; tot += 1
        for j in adj[c]: Nw[j] += 1
    return False

def ob_graph(rng, x, y1, y2, p_in, p_x):
    # X independent (x classes), Y1, Y2 random dense, no Y1-Y2 edges, X-Y edges with prob p_x
    n = x + y1 + y2; G = nx.Graph(); G.add_nodes_from(range(n))
    X = range(x); Y1 = range(x, x + y1); Y2 = range(x + y1, n)
    for Y in (Y1, Y2):
        for a in Y:
            for b in Y:
                if a < b and rng.random() < p_in: G.add_edge(a, b)
    for a in X:
        for b in list(Y1) + list(Y2):
            if rng.random() < p_x: G.add_edge(a, b)
    return G

if __name__ == '__main__':
    kind, r, T, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed); done = 0; nocentre = 0
    while done < T:
        if kind == 'rand':
            G = nx.gnp_random_graph(r, rng.uniform(0.55, 0.7), seed=rng.randrange(10**9))
        else:
            x = r // 3; y1 = (r - x) // 2; y2 = r - x - y1
            G = ob_graph(rng, x, y1, y2, rng.uniform(0.7, 1.0), rng.uniform(0.75, 1.0))
        degs = [d for _, d in G.degree()]
        if min(degs) * 2 <= r or not nx.is_connected(G): continue
        done += 1
        n = r; adj = [sorted(G[i]) for i in range(n)]
        global adjset; adjset = [set(a) for a in adj]
        ok = []
        for c in range(n):
            found = False
            for A in (1, 2, 3):
                for rep in range(6):
                    if run(adj, n, c, A, rng, 40 * n, 0.15 if rep else 0.0): found = True; break
                if found: break
            if found: ok.append(c)
        if not ok: nocentre += 1
        print(f"{kind} r={r} mindeg={min(degs)} ok_centres={len(ok)}/{n} {ok if len(ok) < n else ''}", flush=True)
    print(f"SUMMARY {kind} r={r}: graphs={done} graphs_without_found_centre={nocentre}")
