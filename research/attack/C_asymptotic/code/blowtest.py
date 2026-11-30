#!/usr/bin/env python3
"""Emit g6 lines for: balanced blow-ups F(2) of all connected F on r vertices with min degree > r/2 (r=5,6),
and the trap family G_trap(a,a,a) (a=3,4). One line per graph; pgood mode 0 checks every vertex
(or a chosen anchor)."""
import subprocess, sys
sys.path.insert(0, '.')
from gtools import g6
import networkx as nx
from gtrap import gtrap
out = []
for r in (5, 6):
    d = r // 2 + 1
    for line in subprocess.run(['geng', '-q', '-c', f'-d{d}', str(r)], capture_output=True, text=True).stdout.split():
        F = nx.from_graph6_bytes(line.encode())
        t = 2; E = []
        for (i, j) in F.edges():
            for a in range(t):
                for b in range(t):
                    E.append((i * t + a, j * t + b))
        out.append((f"F={line} blow2", g6(r * t, E)))
for a in (3, 4):
    n, E, X, Y1, Y2 = gtrap(a, a, a, 1)
    out.append((f"Gtrap({a},{a},{a})", g6(n, E)))
for name, s in out: print(name, s)
