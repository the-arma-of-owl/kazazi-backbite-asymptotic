#!/usr/bin/env python3
"""For each graph6 line: does G contain a spanning K_{floor(n/2),ceil(n/2)}?
(iff the complement's connected components can be split into sides of sizes floor/ceil)."""
import sys
sys.path.insert(0, '/home/user/matematik/kazazi/attack/G_switch/code/py')
from hc import parse_g6
for line in sys.stdin:
    t = line.split()
    if not t or t[0] in ('SUMMARY',): continue
    g = t[1] if t[0] in ('D2', 'G') else t[0]
    n, E = parse_g6(g)
    comp_adj = {v: set() for v in range(n)}
    for i in range(n):
        for j in range(i+1, n):
            if frozenset((i, j)) not in E: comp_adj[i].add(j); comp_adj[j].add(i)
    seen = set(); sizes = []
    for v in range(n):
        if v in seen: continue
        st = [v]; seen.add(v); c = 0
        while st:
            x = st.pop(); c += 1
            for y in comp_adj[x]:
                if y not in seen: seen.add(y); st.append(y)
        sizes.append(c)
    target = n // 2
    reach = {0}
    for s in sizes: reach |= {r + s for r in reach}
    print(g, "spanning_bip" if target in reach else "no", sizes)
