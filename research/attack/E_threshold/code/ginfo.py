#!/usr/bin/env python3
# ginfo.py: structural summary of graph6 graphs (one per line; extra fields ignored).
import sys, itertools
import networkx as nx

def info(s):
    G = nx.from_graph6_bytes(s.encode())
    n = G.number_of_nodes()
    degs = sorted(d for _, d in G.degree())
    cut = sorted(nx.articulation_points(G))
    kappa = nx.node_connectivity(G)
    ham = None
    out = [f"{s} n={n} m={G.number_of_edges()} deg={degs} kappa={kappa} cut={cut}"]
    # minimum vertex cuts and component structure
    if kappa >= 1 and kappa <= 3:
        cuts = list(nx.all_node_cuts(G))
        cs = []
        for C in cuts[:6]:
            H = G.copy(); H.remove_nodes_from(C)
            comps = sorted((sorted(c) for c in nx.connected_components(H)), key=len)
            cs.append(f"{sorted(C)}->{comps}")
        out.append("  mincuts: " + "; ".join(cs))
    # toughness-like: max over small S of (#comps(G-S) - |S|)
    best = None
    for k in range(1, min(n, 7)):
        for S in itertools.combinations(range(n), k):
            H = G.copy(); H.remove_nodes_from(S)
            c = nx.number_connected_components(H)
            if best is None or c - k > best[0]:
                best = (c - k, S, c)
    out.append(f"  max c(G-S)-|S| = {best[0]} at S={best[1]} comps={best[2]}")
    out.append("  edges: " + " ".join(f"{u}-{v}" for u, v in sorted(G.edges())))
    return "\n".join(out)

for line in sys.stdin:
    line = line.strip()
    if not line:
        continue
    print(info(line.split()[0]))
