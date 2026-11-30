"""Brute-force test of Lemma E-CL: for small graphs G, b, Ham cycle C of G-b, and t0 in T with 2 d_{G'}(t0) >= N+1
and (|S| >= (N-2)/2 or t0 entry/exit): CL(G^-, b, C^-) must imply CL(G, b, C).
CL computed by BFS in R_b over all Ham paths."""
import sys, collections
sys.path.insert(0, '.')
from rbx import parse_g6, ham_paths_ending, moves, cyc_paths
def comp_map(adj, n, b):
    paths = ham_paths_ending(adj, n, b); comp = {}
    cid = 0
    for P in paths:
        if P in comp: continue
        dq = collections.deque([P]); comp[P] = cid
        while dq:
            Q = dq.popleft()
            for R, k in moves(Q, adj):
                if R not in comp: comp[R] = cid; dq.append(R)
        cid += 1
    return comp
def CL(adj, n, b, C):
    S = adj[b]; comp = comp_map(adj, n, b)
    F, B = cyc_paths(C, adj, b, S)
    cs = {comp[F[x]] for x in S} | {comp[B[x]] for x in S}
    return len(cs) == 1
def ham_cycles(adj, verts, cap=10**9):
    verts = list(verts); s = verts[0]; out = []; vs = set(verts); m = len(verts)
    def dfs(p, used):
        if len(out) >= cap: return
        if len(p) == m:
            if s in adj[p[-1]] and p[1] < p[-1]: out.append(list(p))
            return
        for w in adj[p[-1]]:
            if w in vs and w not in used:
                used.add(w); p.append(w); dfs(p, used); p.pop(); used.discard(w)
    dfs([s], {s}); return out
checked = 0; bad = 0; clfail = 0
for line in sys.stdin:
    line = line.strip()
    if not line: continue
    n, adj = parse_g6(line)
    for b in range(n):
        S = adj[b]; V = [v for v in range(n) if v != b]; N = len(V)
        if len(S) < 2: continue
        for C in ham_cycles(adj, V, 200):
            if CL(adj, n, b, C): continue
            clfail += 1
            for i, t0 in enumerate(C):
                if t0 in S: continue
                dprime = len(adj[t0] - {b})
                p, q = C[i - 1], C[(i + 1) % N]
                if 2 * dprime < N + 1: continue
                if not (len(S) * 2 >= N - 2 or p in S or q in S): continue
                if N - 1 < 3: continue
                # build G^- on vertices V - t0 plus b, relabel
                keep = [v for v in range(n) if v != t0]; idx = {v: k for k, v in enumerate(keep)}
                adj2 = [set() for _ in keep]
                for v in keep:
                    for w in adj[v]:
                        if w != t0: adj2[idx[v]].add(idx[w])
                adj2[idx[p]].add(idx[q]); adj2[idx[q]].add(idx[p])
                C2 = [idx[v] for v in C if v != t0]
                checked += 1
                if CL(adj2, n - 1, idx[b], C2):
                    bad += 1
                    print('LEMMA E-CL VIOLATED', line, 'b', b, 'C', C, 't0', t0)
print('CL-failing configs', clfail, 'lemma instances checked', checked, 'violations', bad)
