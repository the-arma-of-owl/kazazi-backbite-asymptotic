#!/usr/bin/env python3
# tough.py: for graph6 lines, decide whether the graph is 1-tough (c(G-S) <= |S| for all S with c(G-S)>=2).
# Prints counts; with -v prints non-1-tough witnesses / 1-tough graphs.
import sys, itertools
def parse(s):
    n = ord(s[0]) - 63; bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for k in range(5, -1, -1): bits.append((v >> k) & 1)
    adj = [0]*n; b = 0
    for j in range(1, n):
        for i in range(j):
            if bits[b]: adj[i] |= 1 << j; adj[j] |= 1 << i
            b += 1
    return n, adj
def comps(n, adj, mask):
    c = 0; rem = mask
    while rem:
        v = rem & -rem; c += 1; front = v; seen = v
        while front:
            u = (front & -front).bit_length() - 1; front &= front - 1
            nb = adj[u] & rem & ~seen; seen |= nb; front |= nb
        rem &= ~seen
    return c
verbose = '-v' in sys.argv
tot = nt = 0
for line in sys.stdin:
    s = line.split()[0]; n, adj = parse(s); F = (1 << n) - 1; tot += 1; wit = None
    for k in range(1, (n - 1)//2 + 1):
        for S in itertools.combinations(range(n), k):
            m = F
            for v in S: m &= ~(1 << v)
            if comps(n, adj, m) > k: wit = S; break
        if wit: break
    if wit is None:
        nt += 1
        if verbose: print(s, '1-TOUGH')
    elif verbose: print(s, 'non-1-tough', wit)
print(f"graphs={tot} one_tough={nt} non_one_tough={tot-nt}", file=sys.stderr)
