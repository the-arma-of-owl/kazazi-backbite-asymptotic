#!/usr/bin/env python3
"""Simulate the greedy decomposition chain for complete multipartite graphs K_n (n = part sizes).
Node (n, i): anchor in part i.  Conditions:
  (R) |n| >= 2 n_i            (front can leave the anchor's part in one move)
  next part j* = a largest part among parts != i with n_l > 0 (ties: smallest index)
  (H) n_{j*} == 1 or K_{n - e_i} has a Ham path with both ends in part j*
  recurse on (n - e_i, j*).  Base: |n| == 1.
Ham path test: exact DP over colour counts (sequence with no two consecutive equal colours,
first and last colour j)."""
import sys, itertools
from functools import lru_cache

@lru_cache(maxsize=None)
def seq_exists(counts, last, target_last):
    # can we arrange the remaining 'counts' after colour 'last', ending in colour target_last?
    if sum(counts) == 0:
        return last == target_last
    for c in range(len(counts)):
        if counts[c] > 0 and c != last:
            nc = list(counts); nc[c] -= 1
            if seq_exists(tuple(nc), c, target_last):
                return True
    return False

def ham_both_ends(m, j):
    m = list(m)
    if m[j] < 2:
        return False
    m[j] -= 1
    return seq_exists(tuple(m), j, j)

def chain(n, i, trace=None):
    n = list(n)
    while sum(n) > 1:
        N = sum(n)
        if N < 2 * n[i]:
            return False, ('R', tuple(n), i)
        cand = [l for l in range(len(n)) if l != i and n[l] > 0]
        if not cand:
            return False, ('nocand', tuple(n), i)
        js = max(cand, key=lambda l: (n[l], -l))
        m = n[:]; m[i] -= 1
        if m[js] >= 2 and not ham_both_ends(m, js):
            return False, ('H', tuple(n), i, js)
        if trace is not None: trace.append((tuple(n), i, js))
        n = m; i = js
    return True, None

if __name__ == '__main__':
    maxs = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for r in (2, 3, 4):
        bad = []; good = 0; tot = 0
        for n in itertools.product(range(1, maxs + 1), repeat=r):
            if list(n) != sorted(n): continue
            N = sum(n)
            for i in range(r):
                tot += 1
                ok, why = chain(n, i)
                if ok: good += 1
                else: bad.append((n, i, why))
        print(f"r={r}: chain succeeds {good}/{tot}")
        # report failures with max part <= N/2
        for n, i, why in bad:
            if max(n) <= sum(n) / 2:
                print("   balanced failure:", n, "anchor part", i, why)
