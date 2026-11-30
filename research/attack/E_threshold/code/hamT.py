#!/usr/bin/env python3
# hamT.py -- maximum minimum degree of a HAMILTONIAN graph on n vertices with disconnected R(G).
# Let C = (0,1,...,n-1). If G is Hamiltonian with R(G) disconnected, relabel so C is a Ham cycle of G.
# All paths C-e lie in one component; any other component T consists of orderings from which no
# C-adding backbite sequence reaches a C-path, i.e. T is a subset of B = bad orderings of C_n (cbad.c).
# Given T, every edge of a path in T and of C is REQUIRED; every edge used by a move from a path of T
# whose result lies outside T is FORBIDDEN.  T is a union of components of R(G) for some G containing
# C iff required and forbidden edges are disjoint, and then G* = K_n - F(T) is the densest such graph.
# So   max delta = max over such T of  n-1-Delta(F(T)).
# T is found by closure: start from a seed set, add every move result reachable via a required edge
# (a result outside B makes the seed infeasible: it would join the C-component).
# Search: for each seed (up to the dihedral symmetry of C) compute the closure T0 and F(T0); then
# branch-and-bound on "un-forbidding" edges at vertices of maximum forbidden degree (adding the move
# results to T and re-closing).  Exact: explores all minimal ways to lower Delta(F).
import sys, itertools
from functools import lru_cache

n = int(sys.argv[1]); badfile = sys.argv[2]
target = int(sys.argv[3]) if len(sys.argv) > 3 else None   # stop when a T with delta>=target is found

B = []
for line in open(badfile):
    v = tuple(map(int, line.split()))
    if v: B.append(v)
def canon(p): return p if p[0] < p[-1] else tuple(reversed(p))
idx = {canon(p): i for i, p in enumerate(B)}
N = len(B)
def E(p): return frozenset(frozenset((p[i], p[i+1])) for i in range(n-1))
Cedges = frozenset(frozenset((i, (i+1) % n)) for i in range(n))
pathE = [E(p) for p in B]
# moves[i] = list of (edge, j) ; j = index in B or -1 (result is a good ordering)
moves = []
for p in B:
    mv = []
    for k in range(2, n):  # front: target p[k]
        q = tuple(reversed(p[:k])) + p[k:]
        mv.append((frozenset((p[0], p[k])), idx.get(canon(q), -1)))
    for k in range(0, n-2):  # back: target p[k]
        q = p[:k+1] + tuple(reversed(p[k+1:]))
        mv.append((frozenset((p[-1], p[k])), idx.get(canon(q), -1)))
    moves.append(mv)

def close(T, R):
    """close T under moves via required edges; returns (T,R) or None if infeasible"""
    T = set(T); R = set(R); changed = True
    while changed:
        changed = False
        for i in list(T):
            for e, j in moves[i]:
                if e in R:
                    if j < 0: return None
                    if j not in T:
                        T.add(j); R |= pathE[j]; changed = True
    return T, R

def forbidden(T):
    F = set()
    for i in T:
        for e, j in moves[i]:
            if j not in T: F.add(e)   # j==-1 or outside T
    return F

def fdeg(F):
    d = [0]*n
    for e in F:
        for v in e: d[v] += 1
    return d

def decide(T, R, X, d, stats):
    """exact: is there a valid T* containing T (closed), with required R and absent X, s.t. Delta(F(T*))<=n-1-d?"""
    stats[0] += 1
    F = forbidden(T)
    deg = fdeg(F); lim = n-1-d
    if max(deg) <= lim: return (T, F)
    v = max(range(n), key=lambda u: deg[u])
    k = deg[v] - lim
    cands = sorted((e for e in F if v in e and e not in X), key=lambda e: tuple(sorted(e)))
    if len(cands) < k: return None
    Xi = set(X)
    for e in cands:
        newT = set(T); newR = set(R) | {e}; ok = True
        for i in T:
            for e2, j in moves[i]:
                if e2 == e:
                    if j < 0: ok = False; break
                    if j not in newT: newT.add(j); newR |= pathE[j]
            if not ok: break
        if ok and not (newR & Xi):
            res = close(newT, newR)
            if res is not None and not (res[1] & Xi):
                r = decide(res[0], res[1], Xi, d, stats)
                if r: return r
        Xi.add(e)
        if len([c for c in cands if c not in Xi]) < k: break
    return None

# dihedral symmetry: relabel v -> (a*v+b) mod n, a=+-1
def orbit_rep(p):
    reps = []
    for a in (1, -1):
        for b in range(n):
            q = tuple((a*x + b) % n for x in p)
            reps.append(canon(q))
    return min(reps)
seeds = sorted({orbit_rep(p) for p in B})
print(f"n={n} |B|={N} seed orbits={len(seeds)}", flush=True)
dmax = int(sys.argv[3]) if len(sys.argv) > 3 else n-1
best = None
for d in range(1, dmax+1):
    found = None; stats = [0]
    for sd in seeds:
        i = idx[sd]
        res = close({i}, set(Cedges) | pathE[i])
        if res is None: continue
        r = decide(res[0], res[1], set(), d, stats)
        if r: found = r; break
    print(f"d={d}: {'FOUND' if found else 'none'} (nodes {stats[0]})", flush=True)
    if not found: break
    best = (d, found)
if best:
    d, (T, F) = best
    print(f"RESULT n={n}: max delta of a Hamiltonian graph with disconnected R = {d}")
    print("component T:", [B[i] for i in sorted(T)])
    print("forbidden edges:", sorted(tuple(sorted(e)) for e in F))
    import networkx as nx
    G = nx.complete_graph(n); G.remove_edges_from([tuple(e) for e in F])
    print("G* graph6:", nx.to_graph6_bytes(G, header=False).decode().strip(), "delta", min(dict(G.degree()).values()))
else:
    print(f"RESULT n={n}: no Hamiltonian graph with disconnected R")
