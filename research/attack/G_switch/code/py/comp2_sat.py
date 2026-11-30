#!/usr/bin/env python3
"""Search (z3) for a Dirac graph G (min degree >= ceil(n/2)+c) with two Hamiltonian
cycles H = (0,1,...,n-1) and H' (obtained from H by one fixed 2- or 3-opt move) such
that {H, H'} is a whole component of the K-switch graph (K=3): every other
reconnection of H or of H' is invalid in G.  Loops over all move types up to rotation.
Usage: comp2_sat.py n [c]"""
import sys, itertools
import z3

n = int(sys.argv[1]); c = int(sys.argv[2]) if len(sys.argv) > 2 else 0

def norm(u, v):
    u %= n; v %= n
    return (u, v) if u < v else (v, u)

def cyc_edges(seq):
    return {norm(seq[i], seq[(i + 1) % len(seq)]) for i in range(len(seq))}

def reconnections(seq):
    """all 2-opt and pure 3-opt reconnections of cycle seq: yields (added_edges, removed_edges, new_seq)."""
    L = len(seq)
    for i in range(L):
        for j in range(i + 1, L):
            if j == i + 1 or (i == 0 and j == L - 1): continue
            rem = [norm(seq[i], seq[(i + 1) % L]), norm(seq[j], seq[(j + 1) % L])]
            add = [norm(seq[i], seq[j]), norm(seq[(i + 1) % L], seq[(j + 1) % L])]
            new = seq[:i + 1] + seq[i + 1:j + 1][::-1] + seq[j + 1:]
            yield add, rem, new
    for p0 in range(L):
        for p1 in range(p0 + 1, L):
            for p2 in range(p1 + 1, L):
                A = seq[p0 + 1:p1 + 1]; B = seq[p1 + 1:p2 + 1]; C = seq[p2 + 1:] + seq[:p0 + 1]
                rem = [norm(C[-1], A[0]), norm(A[-1], B[0]), norm(B[-1], C[0])]
                for new in (C + A[::-1] + B[::-1], C + B + A, C + B + A[::-1], C + B[::-1] + A):
                    E = cyc_edges(new)
                    add = sorted(E - cyc_edges(seq))
                    if not add: continue
                    yield add, rem, new

base = list(range(n))
Ebase = cyc_edges(base)
moves = []
seen = set()
for add, rem, new in reconnections(base):
    key = frozenset(cyc_edges(new))
    # canonical up to rotation of positions: require 0 to be an endpoint of a removed edge (0,1)
    if (0, 1) not in rem: continue
    if key in seen: continue
    seen.add(key)
    moves.append((add, new))
print("n=%d c=%d move types (with edge (0,1) removed): %d" % (n, c, len(moves)), flush=True)

need = (n + 1) // 2 + c
found = 0
for idx, (madd, H2) in enumerate(moves):
    X = {}
    def var(u, v):
        u, v = norm(u, v)
        if (u, v) in Ebase: return True
        if (u, v) not in X: X[(u, v)] = z3.Bool("x_%d_%d" % (u, v))
        return X[(u, v)]
    s = z3.Solver()
    for (u, v) in madd: s.add(var(u, v) if var(u, v) is not True else True)
    for v in range(n):
        terms = []; fixed = 0
        for u in range(n):
            if u == v: continue
            x = var(u, v)
            if x is True: fixed += 1
            else: terms.append((x, 1))
        s.add(z3.PbGe(terms, need - fixed))
    keyH = frozenset(Ebase); keyH2 = frozenset(cyc_edges(H2))
    def forbid_from(seq, allowed_target):
        for add, rem, new in reconnections(seq):
            k = frozenset(cyc_edges(new))
            if k == allowed_target or k == frozenset(cyc_edges(seq)): continue
            lits = [var(u, v) for (u, v) in add]
            lits = [l for l in lits if l is not True]
            if not lits:
                return False
            s.add(z3.Not(z3.And(lits)) if len(lits) > 1 else z3.Not(lits[0]))
        return True
    if not forbid_from(base, keyH2): continue
    if not forbid_from(H2, keyH): continue
    r = s.check()
    if r == z3.sat:
        found += 1
        m = s.model()
        Ed = set()
        for u in range(n):
            for v in range(u + 1, n):
                x = var(u, v)
                if x is True or z3.is_true(m.eval(x)): Ed.add((u, v))
        bits = []
        for j in range(1, n):
            for i in range(j): bits.append(1 if (i, j) in Ed else 0)
        while len(bits) % 6: bits.append(0)
        g = chr(63 + n) + "".join(chr(63 + int("".join(map(str, bits[k:k+6])), 2)) for k in range(0, len(bits), 6))
        print("SAT move", idx, "H2=", H2, "G6", g, flush=True)
        break
print("done: found", found)
