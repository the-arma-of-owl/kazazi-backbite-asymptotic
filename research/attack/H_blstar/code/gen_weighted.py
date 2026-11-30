#!/usr/bin/env python3
"""Generate weighted instances (H, m): all connected graphs H on h vertices (geng), part sizes m in [1..K]^h,
keeping those whose blow-up F = H(m) has delta(F) >= r/2 + slack (r = sum m), i.e. sum_{b~a} m_b >= r/2 + slack
for every a.  Optionally only r >= rmin.  Dedupe (H,m) up to automorphisms of H (canonical: lexicographically
smallest m over Aut(H))."""
import sys, itertools, subprocess
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

def main():
    h, K, slack2, rmin = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    # slack2: require 2*sum_{b~a} m_b >= r + slack2
    out = subprocess.run(['geng', '-q', '-c', str(h)], capture_output=True, text=True).stdout.split()
    cnt = 0
    for g in out:
        G = nx.from_graph6_bytes(g.encode()); nbr = [sorted(G[i]) for i in range(h)]
        auts = [tuple(m[i] for i in range(h)) for m in GraphMatcher(G, G).isomorphisms_iter()]
        seen = set()
        for m in itertools.product(range(1, K + 1), repeat=h):
            r = sum(m)
            if r < rmin: continue
            if any(2 * sum(m[b] for b in nbr[a]) < r + slack2 for a in range(h)): continue
            # canonical over automorphisms: m o sigma
            can = min(tuple(m[s[i]] for i in range(h)) for s in auts)
            if can in seen: continue
            seen.add(can)
            print(g, *m); cnt += 1
    print(f"# h={h} K={K} instances={cnt}", file=sys.stderr)

main()
