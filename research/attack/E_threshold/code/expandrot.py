#!/usr/bin/env python3
# expandrot.py: expand cbadrot output (directed bad orderings with q[0]=0, one per rotation class)
# into the full list of bad orderings of C_n, one per reversal class (q[0] < q[n-1]), as cbad.c writes.
import sys
n = int(sys.argv[1]); out = set()
for line in open(sys.argv[2]):
    q = list(map(int, line.split()))
    if not q: continue
    for r in range(n):
        p = [(x + r) % n for x in q]
        if p[0] > p[-1]: p.reverse()
        out.add(tuple(p))
for p in sorted(out): print(' '.join(map(str, p)))
print(len(out), file=sys.stderr)
