#!/usr/bin/env python3
"""Random 'bipartite-like' Dirac graphs: K_{m,m} minus an r-regular bipartite graph R,
plus r-regular graphs inside each side (so every degree is exactly m = n/2), and
variants with r_in > r_out.  Usage: bipnear.py m r count seed [rin]  -> graph6 lines."""
import sys, random

def to_g6(n, E):
    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if (i, j) in E else 0)
    while len(bits) % 6: bits.append(0)
    return chr(63 + n) + "".join(chr(63 + int("".join(map(str, bits[k:k+6])), 2)) for k in range(0, len(bits), 6))

def rand_reg_bip(m, r, rng):
    # union of r random disjoint perfect matchings between [0,m) and [0,m)
    while True:
        used = set(); ok = True
        for _ in range(r):
            for _t in range(200):
                p = list(range(m)); rng.shuffle(p)
                if all((i, p[i]) not in used for i in range(m)):
                    used |= {(i, p[i]) for i in range(m)}; break
            else:
                ok = False; break
        if ok: return used

def rand_reg(m, r, rng):
    # random r-regular simple graph on m vertices via configuration model with rejection
    for _ in range(10000):
        pts = [v for v in range(m) for _ in range(r)]
        rng.shuffle(pts)
        E = set(); ok = True
        for k in range(0, len(pts), 2):
            u, v = pts[k], pts[k+1]
            if u == v or (min(u, v), max(u, v)) in E: ok = False; break
            E.add((min(u, v), max(u, v)))
        if ok: return E
    return None

m = int(sys.argv[1]); r = int(sys.argv[2]); cnt = int(sys.argv[3]); rng = random.Random(int(sys.argv[4]))
rin = int(sys.argv[5]) if len(sys.argv) > 5 else r
n = 2 * m
out = set()
tries = 0
while len(out) < cnt and tries < 50 * cnt:
    tries += 1
    R = rand_reg_bip(m, r, rng)
    EA = rand_reg(m, rin, rng) if rin > 0 else set()
    EB = rand_reg(m, rin, rng) if rin > 0 else set()
    if EA is None or EB is None: continue
    E = set()
    for i in range(m):
        for j in range(m):
            if (i, j) not in R: E.add((i, m + j))
    E |= {(u, v) for (u, v) in EA}
    E |= {(m + u, m + v) for (u, v) in EB}
    E = {(min(u, v), max(u, v)) for (u, v) in E}
    deg = [0] * n
    for (u, v) in E: deg[u] += 1; deg[v] += 1
    if min(deg) * 2 < n: continue
    out.add(to_g6(n, E))
for g in sorted(out): print(g)
