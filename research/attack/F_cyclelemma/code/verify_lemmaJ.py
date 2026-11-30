"""Verify Lemma J soundness: whenever the crossing condition holds, F_x and B_y are in one R_b-component,
and the explicit <=5-move walk is valid. Random Dirac-ish graphs, n=7..10."""
import sys, random; sys.path.insert(0, '.')
from rbx import *
def is_move(P, Q, adj):
    return any(R == Q for R, k in moves(P, adj))
def walkJ(adj, C, x, y, b):
    """explicit walk from F_x to B_y via Lemma J; returns list of paths or None if condition fails."""
    m = len(C); pos = {v: i for i, v in enumerate(C)}
    i = pos[x]; jdx = pos[y]
    W = []; k = (i + 1) % m
    while C[k] != y: W.append(C[k]); k = (k + 1) % m
    if not W: return None
    P = []; k = jdx
    while True:
        P.append(C[k])
        if C[k] == x: break
        k = (k + 1) % m
    w1, wm = W[0], W[-1]
    for j in range(len(P) - 1):  # 0-based: p_j=P[j], p_{j+1}=P[j+1]
        if wm in adj[P[j]] and w1 in adj[P[j+1]]:
            seq = []
            cur = tuple(W) + tuple(P) + (b,); seq.append(cur)
            # bb at w1 with target P[j+1]
            t = cur.index(P[j+1]); cur = cur[t-1::-1] + cur[t:]; seq.append(cur)
            if j >= 1:
                t = cur.index(wm); cur = cur[t-1::-1] + cur[t:]; seq.append(cur)
            # reversal
            cur = cur[-2::-1] + (b,); seq.append(cur)
            # bb at q1=x with target w1 (if k>=2), then bb at q_k with target q_{k+1}
            Q = tuple(reversed(P)); kk = len(P) - 1 - j  # q_k = P[j+1]
            if kk >= 2:
                t = cur.index(w1); cur = cur[t-1::-1] + cur[t:]; seq.append(cur)
            t = cur.index(Q[kk]); cur = cur[t-1::-1] + cur[t:]; seq.append(cur)
            return seq
    return None
def find_cycle(adj, V):
    V = list(V); random.shuffle(V); s = V[0]; path = [s]; used = {s}; res = [None]
    def dfs():
        if len(path) == len(V):
            if s in adj[path[-1]]: res[0] = list(path); return True
            return False
        nb = [w for w in adj[path[-1]] if w in Vset and w not in used]; random.shuffle(nb)
        for w in nb:
            path.append(w); used.add(w)
            if dfs(): return True
            path.pop(); used.discard(w)
        return False
    Vset = set(V)
    dfs(); return res[0]
random.seed(1)
checked = 0; bad = 0
for trial in range(400):
    n = random.choice([7, 8, 9, 10]); p = random.uniform(0.45, 0.8)
    adj = [set() for _ in range(n)]
    for a in range(n):
        for c in range(a+1, n):
            if random.random() < p: adj[a].add(c); adj[c].add(a)
    b = random.randrange(n); S = adj[b]
    if len(S) < 2: continue
    # find a Ham cycle of G-b by random DFS
    V = [v for v in range(n) if v != b]
    cyc = find_cycle(adj, V)
    if cyc is None: continue
    F, B = cyc_paths(cyc, adj, b, S)
    for x in S:
        for y in S:
            if x == y: continue
            seq = walkJ(adj, cyc, x, y, b)
            if seq is None: continue
            checked += 1
            ok = seq[0] == F[x] and seq[-1] == B[y] and all(is_move(seq[i], seq[i+1], adj) for i in range(len(seq)-1))
            if not ok:
                bad += 1
                if bad < 5: print('BAD', n, sorted(map(sorted, adj)), b, cyc, x, y, seq)
print('Lemma J walks checked', checked, 'bad', bad)
