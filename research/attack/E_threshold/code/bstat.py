#!/usr/bin/env python3
# bstat.py: for the bad set B_n of C_n, distribution of the number of front moves of a bad ordering
# that land again in B_n (max over orderings, and the max of min(front_in_B, back_in_B)).
import sys, collections
n = int(sys.argv[1]); B = [tuple(map(int, l.split())) for l in open(sys.argv[2]) if l.strip()]
def canon(p): return p if p[0] < p[-1] else tuple(reversed(p))
S = set(B)
fr = collections.Counter(); both = collections.Counter(); mx = (0, None)
for p in B:
    f = sum(1 for k in range(2, n) if canon(tuple(reversed(p[:k])) + p[k:]) in S)
    b = sum(1 for k in range(0, n-2) if canon(p[:k+1] + tuple(reversed(p[k+1:]))) in S)
    fr[f] += 1; fr[b] += 1; both[min(f, b)] += 1
    if max(f, b) > mx[0]: mx = (max(f, b), p)
print(f"n={n} |B|={len(B)} per-end in-B move counts: {sorted(fr.items())}  min(front,back): {sorted(both.items())}  max={mx}")
