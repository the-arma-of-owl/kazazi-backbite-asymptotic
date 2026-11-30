#!/usr/bin/env python3
"""Search (z3) for a graph G on n vertices with min degree >= ceil(n/2)+c that has a
Hamiltonian cycle H = 0,1,...,n-1 with NO neighbour under switches of size <= K
(K=2: no valid 2-opt; K=3: no valid 2-opt and no valid 3-opt reconnection).
Such an H is an isolated vertex of the K-switch graph, so H_G is not K-switch
irreducible as soon as G has a second Hamiltonian cycle.
Usage: iso3_sat.py n [c] [K] [ore]
Prints the graph6 string of a solution, or UNSAT."""
import sys, itertools
import z3

n = int(sys.argv[1]); c = int(sys.argv[2]) if len(sys.argv) > 2 else 0
K = int(sys.argv[3]) if len(sys.argv) > 3 else 3
ore = len(sys.argv) > 4 and sys.argv[4] == 'ore'

X = {}
def var(u, v):
    if u > v: u, v = v, u
    if (v - u) % n in (1, n - 1): return True
    if (u, v) not in X: X[(u, v)] = z3.Bool("x_%d_%d" % (u, v))
    return X[(u, v)]
for u in range(n):
    for v in range(u + 1, n): var(u, v)

s = z3.Solver()
need = (n + 1) // 2 + c
if not ore:
    for v in range(n):
        terms = [(var(v, u), 1) for u in range(n) if u != v and not isinstance(var(v, u), bool)]
        fixed = sum(1 for u in range(n) if u != v and isinstance(var(v, u), bool))
        s.add(z3.PbGe(terms, need - fixed))
else:
    # Ore: d(u)+d(v) >= n for non-adjacent u,v
    deg = {}
    for v in range(n):
        deg[v] = z3.Sum([z3.If(var(v, u), 1, 0) if not isinstance(var(v, u), bool) else 1 for u in range(n) if u != v])
    for (u, v), xv in X.items():
        s.add(z3.Or(xv, deg[u] + deg[v] >= n))

def E(u, v):
    return frozenset((u % n, v % n))

nclauses = 0
def forbid(added, removed):
    global nclauses
    added = set(added)
    if added == set(removed): return
    lits = []
    for e in added:
        u, v = tuple(e)
        x = var(u, v)
        if x is True: continue
        lits.append(x)
    if not lits:
        raise SystemExit("pattern always valid -> impossible (n=%d)" % n)
    s.add(z3.Not(z3.And(lits)) if len(lits) > 1 else z3.Not(lits[0]))
    nclauses += 1

V = list(range(n))
# 2-opt
for i in range(n):
    for j in range(i + 1, n):
        if j == i + 1 or (i == 0 and j == n - 1): continue
        rem = [E(i, i + 1), E(j, j + 1)]
        forbid([E(i, j), E(i + 1, j + 1)], rem)
if K >= 3:
    for p0 in range(n):
        for p1 in range(p0 + 1, n):
            for p2 in range(p1 + 1, n):
                a1, a2 = (p0 + 1) % n, p1
                b1, b2 = (p1 + 1) % n, p2
                c1, c2 = (p2 + 1) % n, p0
                rem = [E(c2, a1), E(a2, b1), E(b2, c1)]
                pats = [[(c2, a2), (a1, b2), (b1, c1)],
                        [(c2, b1), (b2, a1), (a2, c1)],
                        [(c2, b1), (b2, a2), (a1, c1)],
                        [(c2, b2), (b1, a1), (a2, c1)]]
                for P in pats:
                    added = [E(u, v) for (u, v) in P]
                    if len(set(added)) < 3: continue
                    # skip if an added edge is a kept cycle edge (cannot be a valid reconnection)
                    kept = {E(t, t + 1) for t in range(n)} - set(rem)
                    if any(e in kept for e in added): continue
                    forbid(added, rem)

print("n=%d c=%d K=%d vars=%d clauses=%d" % (n, c, K, len(X), nclauses), flush=True)
r = s.check()
print(r)
if r == z3.sat:
    m = s.model()
    Ed = set()
    for u in range(n):
        for v in range(u + 1, n):
            x = var(u, v)
            if x is True or z3.is_true(m.eval(x)): Ed.add((u, v))
    # graph6
    bits = []
    for j in range(1, n):
        for i in range(j): bits.append(1 if (i, j) in Ed else 0)
    while len(bits) % 6: bits.append(0)
    g = chr(63 + n) + "".join(chr(63 + int("".join(map(str, bits[k:k+6])), 2)) for k in range(0, len(bits), 6))
    deg = [sum(1 for e in Ed if v in e) for v in range(n)]
    print("G6", g, "degrees", deg)
