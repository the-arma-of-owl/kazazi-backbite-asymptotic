#!/usr/bin/env python3
"""Structured Dirac families -> graph6 on stdout (one per line, with a tag on stderr-list).
Usage: families.py NMAX  (emits all families with n <= NMAX and delta >= n/2)."""
import sys, itertools

def to_g6(n, E):
    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if (i, j) in E or (j, i) in E else 0)
    while len(bits) % 6: bits.append(0)
    s = chr(63 + n)
    for k in range(0, len(bits), 6):
        v = 0
        for b in bits[k:k+6]: v = 2*v + b
        s += chr(63 + v)
    return s

def mindeg(n, E):
    d = [0]*n
    for (i, j) in E: d[i] += 1; d[j] += 1
    return min(d)

def norm(E):
    return {(min(i, j), max(i, j)) for (i, j) in E if i != j}

fams = []
def add(tag, n, E):
    E = norm(E)
    if 2*mindeg(n, E) >= n:
        fams.append((tag, n, E))

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12

# 1. K_{p,p,q} minus a perfect matching between the two p-parts
for p in range(3, 9):
    for q in range(1, 5):
        n = 2*p + q
        if n > NMAX: continue
        A = list(range(p)); B = list(range(p, 2*p)); C = list(range(2*p, n))
        E = {(a, b) for a in A for b in B if b - p != a}
        E |= {(x, c) for x in A + B for c in C}
        add("Kppq-PM p=%d q=%d" % (p, q), n, E)
# 2. K_k x K_2 (two cliques joined by a perfect matching)
for k in range(3, 9):
    n = 2*k
    if n > NMAX: continue
    E = {(i, j) for i in range(k) for j in range(i+1, k)} | {(k+i, k+j) for i in range(k) for j in range(i+1, k)} | {(i, k+i) for i in range(k)}
    add("KkxK2 k=%d" % k, n, E)
# 3. chain clique - independent - clique (KPS Ex.3.5 shape) sizes (p,q,r)
for p in range(1, 8):
    for q in range(1, 8):
        for r in range(1, 8):
            n = p + q + r
            if n > NMAX or n < 5: continue
            A1 = list(range(p)); A2 = list(range(p, p+q)); A3 = list(range(p+q, n))
            E = {(i, j) for i in A1 for j in A1 if i < j} | {(i, j) for i in A3 for j in A3 if i < j}
            E |= {(i, j) for i in A1 for j in A2} | {(i, j) for i in A2 for j in A3}
            add("chain p=%d q=%d r=%d" % (p, q, r), n, E)
# 4. K_{m,m+s} + perfect matching (or near) inside the big side
for m in range(2, 8):
    for s in range(0, 4):
        n = 2*m + s
        if n > NMAX: continue
        A = list(range(m)); B = list(range(m, n))
        E = {(a, b) for a in A for b in B}
        Bl = B[:]
        for t in range(0, len(Bl) - 1, 2): E.add((Bl[t], Bl[t+1]))
        if len(Bl) % 2: E.add((Bl[-1], Bl[0]))
        add("Kmms+PM m=%d s=%d" % (m, s), n, E)
        # also matching inside A too
        E2 = set(E)
        for t in range(0, len(A) - 1, 2): E2.add((A[t], A[t+1]))
        add("Kmms+PM+PMA m=%d s=%d" % (m, s), n, E2)
# 5. circulants C_n(S) with delta >= n/2
for n in range(6, NMAX + 1):
    half = n // 2
    for r in range(1, half + 1):
        for S in itertools.combinations(range(1, half + 1), r):
            E = {(i, (i + s) % n) for i in range(n) for s in S}
            add("circ n=%d S=%s" % (n, ",".join(map(str, S))), n, E)
# 6. complement of disjoint union of small cliques / cycles (Delta(complement) <= n/2-1)
for n in range(6, NMAX + 1):
    for t in range(2, n // 2 + 1):
        # complement of (n/t copies of K_t) if t | n  -> complete multipartite
        if n % t == 0:
            parts = [list(range(i*t, (i+1)*t)) for i in range(n // t)]
            E = {(i, j) for i in range(n) for j in range(i+1, n) if i // t != j // t}
            add("Kmulti n=%d t=%d" % (n, t), n, E)
    # complement of C_n, complement of C_a + C_b
    for a in range(3, n - 2):
        b = n - a
        if b < 3 or a > b: continue
        nonE = {(i, (i+1) % a) for i in range(a)} | {(a + i, a + (i+1) % b) for i in range(b)}
        nonE = norm(nonE)
        E = {(i, j) for i in range(n) for j in range(i+1, n) if (i, j) not in nonE}
        add("co(C%d+C%d)" % (a, b), n, E)
# 7. prism-like: complement of (two triangles + perfect matching) generalised: complement of K_t x K_2
for t in range(3, 8):
    n = 2*t
    if n > NMAX: continue
    nonE = {(i, j) for i in range(t) for j in range(i+1, t)} | {(t+i, t+j) for i in range(t) for j in range(i+1, t)} | {(i, t+i) for i in range(t)}
    nonE = norm(nonE)
    E = {(i, j) for i in range(n) for j in range(i+1, n) if (i, j) not in nonE}
    add("co(KtxK2) t=%d" % t, n, E)

out = open(sys.argv[2], "w") if len(sys.argv) > 2 else None
for tag, n, E in fams:
    g = to_g6(n, E)
    print(g)
    if out: out.write("%s\t%d\t%s\n" % (g, n, tag))
