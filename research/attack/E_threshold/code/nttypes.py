#!/usr/bin/env python3
# types.py n d : list all (s, component sizes) with s>=1, exactly s+1 components of G-S, every component
# of size >= max(1, d-s+1) (a vertex of a component C has degree <= |C|-1+s), sizes summing to n-s.
# These are all possible "non-1-tough witnesses" S of a graph on n vertices with a Hamiltonian path
# and minimum degree >= d (c(G-S) >= s+1 is forced to be = s+1 by the Hamiltonian path).
import sys
n, d = int(sys.argv[1]), int(sys.argv[2])
def parts(total, k, lo, mx):
    if k == 0:
        if total == 0: yield ()
        return
    for x in range(min(mx, total - lo*(k-1)), lo-1, -1):
        for rest in parts(total - x, k-1, lo, x): yield (x,) + rest
for s in range(1, n):
    lo = max(1, d - s + 1)
    for p in parts(n - s, s + 1, lo, n):
        print(s, *p)
