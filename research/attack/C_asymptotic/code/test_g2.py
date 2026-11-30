#!/usr/bin/env python3
"""Direct check of the G2 translation mechanism.
G' = H' + v.  Q = G'-path ending at c with v interior, x = pred(v), y = succ(v), xy not in H'.
O = Q - v is a Ham path of H' + xy ending at c.  Take a shortest walk O = O_0 -> ... -> O_t in R_c(H'+xy)
ending at the first path not containing xy.  Translate every move (same front, same target vertex) to Q_s
(= O_s with v inserted between x and y) and check: each translated move is a legal G'-move, the result of
move s<t-1 is O_{s+1} with v inserted between x and y, and the last one gives (v, O_t)."""
import sys, random, itertools
from collections import deque

def moves(P, adj):
    # front moves of P (tuple, P[-1] fixed): yield (k, result) for target index k (0-based, k>=2)
    f = P[0]
    for k in range(2, len(P)):
        if P[k] in adj[f]:
            yield k, tuple(reversed(P[:k])) + P[k:]

def ham_paths_ending(n, adj, c):
    res = []
    def rec(path, used):
        if len(path) == n:
            res.append(tuple(reversed(path))); return
        for w in adj[path[-1]]:
            if not used >> w & 1: rec(path + [w], used | 1 << w)
    rec([c], 1 << c); return res

def has_edge(P, x, y):
    return any({P[i], P[i + 1]} == {x, y} for i in range(len(P) - 1))

def insert_v(O, x, y, v):
    for i in range(len(O) - 1):
        if {O[i], O[i + 1]} == {x, y}:
            return O[:i + 1] + (v,) + O[i + 1:]
    raise ValueError

def check(seed, h):
    rng = random.Random(seed)
    v = h; n = h + 1
    adjH = {i: set() for i in range(h)}
    perm = list(range(h)); rng.shuffle(perm)
    for i in range(h - 1): adjH[perm[i]].add(perm[i + 1]); adjH[perm[i + 1]].add(perm[i])
    for i in range(h - 2): adjH[perm[i]].add(perm[i + 2]); adjH[perm[i + 2]].add(perm[i])
    q = rng.choice([0.0, 0.1, 0.25])
    for i in range(h):
        for j in range(i + 1, h):
            if rng.random() < q: adjH[i].add(j); adjH[j].add(i)
    c = perm[0]
    Nv = set(rng.sample(range(h), rng.randint(2, h)))
    adjG = {i: set(adjH[i]) for i in range(h)}; adjG[v] = set(Nv)
    for x in Nv: adjG[x].add(v)
    Qs = [Q for Q in ham_paths_ending(n, adjG, c) if Q[0] != v]
    cases = 0
    for Q in Qs:
        i = Q.index(v); x, y = Q[i - 1], Q[i + 1]
        if y in adjH[x]: continue
        cases += 1
        adjX = {a: set(adjH[a]) for a in range(h)}; adjX[x].add(y); adjX[y].add(x)
        O = Q[:i] + Q[i + 1:]
        # BFS in R_c(H'+xy) to first path without xy
        par = {O: None}; dq = deque([O]); goal = None
        while dq:
            P = dq.popleft()
            if not has_edge(P, x, y): goal = P; break
            for k, R in moves(P, adjX):
                if R not in par: par[R] = (P, k); dq.append(R)
        if goal is None:
            print("no walk (R_c(H'+xy) does not reach an H'-path)", seed); return cases, False
        walk = []; P = goal
        while par[P] is not None: Pp, k = par[P]; walk.append((Pp, k, P)); P = Pp
        walk.reverse()
        Qcur = Q
        for s, (Pp, k, Pn) in enumerate(walk):
            target = Pp[k]
            if Qcur[0] != Pp[0]: print("front mismatch", seed); return cases, False
            kk = Qcur.index(target)
            if kk < 2 or target not in adjG[Qcur[0]]: print("illegal translated move", seed); return cases, False
            Qn = tuple(reversed(Qcur[:kk])) + Qcur[kk:]
            last = (s == len(walk) - 1)
            exp = ((v,) + Pn) if last else insert_v(Pn, x, y, v)
            if Qn != exp: print("result mismatch", seed, s, last); return cases, False
            Qcur = Qn
        # final state: (v, O_t) with O_t an H'-path and v adjacent to its first vertex
        if not (Qcur[0] == v and Qcur[1] in Nv): print("bad final", seed); return cases, False
    return cases, True

if __name__ == '__main__':
    T = int(sys.argv[1]); tot = 0; ok = True
    for seed in range(T):
        h = 6 + seed % 3
        cs, good = check(seed, h); tot += cs; ok &= good
    print(f"checked {tot} G2-states over {T} random instances (h=6..8): all translations valid = {ok}")
