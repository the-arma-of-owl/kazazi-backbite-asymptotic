#!/usr/bin/env python3
"""Catalogue of 'Option A' intermediate cycles C'' between C_x in K(Q) and C'_y in K(Q').
Model: Q = a ... c d ... b (head a..c = q1..q_{k-1}, tail d..b), Q' = c ... a d ... b.
We build an abstract path with named vertices and segments, compute C_x, C'_y,
their common forest F, and enumerate all perfect matchings M on F's path endpoints
with F+M a Hamiltonian cycle, |M ∩ conn(C_x)|>=1, |M ∩ conn(C'_y)|>=1.
Reports the extra (non-connector) edges required."""
import itertools

def cyc_edges(seq):
    n = len(seq); return {frozenset((seq[i], seq[(i+1) % n])) for i in range(n)}

def analyse(Q, k, x, y):
    # Q: list of vertex names, k = index (0-based) of d; a=Q[0], b=Q[-1], c=Q[k-1]
    n = len(Q); a, b, c, d = Q[0], Q[-1], Q[k-1], Q[k]
    Qp = Q[:k][::-1] + Q[k:]
    def closure(P, z):
        i = P.index(z)  # crossing: remove P[i]P[i+1], add P[0]P[i+1], P[-1]P[i]
        return P[:i+1] + P[i+1:][::-1]
    Cx = closure(Q, x); Cy = closure(Qp, y)
    E1, E2 = cyc_edges(Cx), cyc_edges(Cy)
    F = E1 & E2
    # components (paths) of F
    adjF = {v: [] for v in Q}
    for e in F:
        u, w = tuple(e); adjF[u].append(w); adjF[w].append(u)
    ends = [v for v in Q if len(adjF[v]) <= 1]
    # map endpoint -> path id
    pid = {}; paths = []
    seen = set()
    for v in Q:
        if v in seen or len(adjF[v]) == 2: continue
        # walk
        comp = [v]; seen.add(v); prev = None; cur = v
        while True:
            nxt = [w for w in adjF[cur] if w != prev]
            if not nxt: break
            prev, cur = cur, nxt[0]; comp.append(cur); seen.add(cur)
            if len(adjF[cur]) <= 1: break
        paths.append(comp)
        for w in (comp[0], comp[-1]): pid[w] = len(paths) - 1
    conn1 = E1 - F; conn2 = E2 - F
    epts = sorted(set(pid))
    res = []
    # enumerate perfect matchings on endpoints (single-vertex paths have endpoint twice: handle via degree)
    need = {v: (2 if len(adjF[v]) == 0 else 1) for v in epts}
    def rec(M, deg):
        free = [v for v in epts if deg[v] < need[v]]
        if not free:
            yield list(M); return
        v = free[0]
        for w in epts:
            if w == v or deg[w] >= need[w]: continue
            e = frozenset((v, w))
            if e in M or e in F: continue
            M.append(e); deg[v] += 1; deg[w] += 1
            yield from rec(M, deg)
            M.pop(); deg[v] -= 1; deg[w] -= 1
    seenM = set()
    for M in rec([], {v: 0 for v in epts}):
        key = frozenset(M)
        if key in seenM: continue
        seenM.add(key)
        E = F | key
        # single Hamiltonian cycle?
        adj = {v: [] for v in Q}
        for e in E:
            u, w = tuple(e); adj[u].append(w); adj[w].append(u)
        if any(len(adj[v]) != 2 for v in Q): continue
        st = Q[0]; prev = None; cur = st; cnt = 0
        while True:
            nx = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
            prev, cur = cur, nx; cnt += 1
            if cur == st: break
        if cnt != n: continue
        m1 = len(key & conn1); m2 = len(key & conn2)
        if m1 >= 1 and m2 >= 1:
            extra = sorted(tuple(sorted(e)) for e in key - conn1 - conn2)
            res.append((m1, m2, extra))
    return paths, sorted(conn1, key=sorted), sorted(conn2, key=sorted), res

if __name__ == "__main__":
    # generic configurations. Vertices named; segments of length >=2 between named ones.
    def build(spec):
        # spec: list of tokens; '.' tokens expand to two filler vertices
        Q = []; cnt = 0
        for t in spec:
            if t == '.':
                Q += ['f%d' % cnt, 'f%d' % (cnt+1)]; cnt += 2
            else:
                Q.append(t)
        return Q
    cases = {
      "tail x<y": (['a','.','c','d','.','x','x+','.','y','y+','.','b'], 'x', 'y'),
      "tail y<x": (['a','.','c','d','.','y','y+','.','x','x+','.','b'], 'x', 'y'),
      "x tail, y head": (['a','.','y-','y','.','c','d','.','x','x+','.','b'], 'x', 'y'),
      "x head, y tail": (['a','.','x','x+','.','c','d','.','y','y+','.','b'], 'x', 'y'),
      "head x<y": (['a','.','x','x+','.','y-','y','.','c','d','.','b'], 'x', 'y'),
      "head y<x": (['a','.','y-','y','.','x','x+','.','c','d','.','b'], 'x', 'y'),
    }
    for name, (spec, x, y) in cases.items():
        Q = build(spec); k = Q.index('d')
        paths, c1, c2, res = analyse(Q, k, x, y)
        print("==", name, " #paths of F:", len(paths), " ends:", [(p[0], p[-1]) for p in paths])
        print("   conn(C_x):", [tuple(sorted(e)) for e in c1])
        print("   conn(C'_y):", [tuple(sorted(e)) for e in c2])
        for m1, m2, extra in sorted(res, key=lambda r: (len(r[2]), r[2])):
            print("   C'' uses %d of C_x, %d of C'_y; extra edges needed: %s" % (m1, m2, extra))
