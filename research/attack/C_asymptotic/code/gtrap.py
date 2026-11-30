#!/usr/bin/env python3
"""G_trap(x, y1, y2, cliques): X independent (size x) complete to Y1 and Y2; Y1, Y2 internally complete
(or independent if cliques=0), no Y1-Y2 edges.  Prints g6 lines with anchors for rbc: 'g6 c'."""
import sys
sys.path.insert(0, '.')
from gtools import g6
def gtrap(x, y1, y2, cl=1):
    X = list(range(x)); Y1 = list(range(x, x + y1)); Y2 = list(range(x + y1, x + y1 + y2))
    E = [(a, b) for a in X for b in Y1 + Y2]
    if cl:
        E += [(a, b) for i, a in enumerate(Y1) for b in Y1[i + 1:]]
        E += [(a, b) for i, a in enumerate(Y2) for b in Y2[i + 1:]]
    return x + y1 + y2, E, X, Y1, Y2
if __name__ == '__main__':
    x, y1, y2 = map(int, sys.argv[1:4]); cl = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    n, E, X, Y1, Y2 = gtrap(x, y1, y2, cl)
    s = g6(n, E)
    print(f"{s} {Y1[0]}"); print(f"{s} {X[0]}"); print(f"{s} {Y2[0]}")
