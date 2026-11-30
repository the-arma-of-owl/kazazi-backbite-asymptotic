# For RL pairs (A,B,C,b) with |C|>=2 in Dirac graphs (even n): smallest j such that the twins are
# connected in R_{c_j}(G - {c_{j+1},...,c_t,b}) (j = t+1 means anchor b, whole graph).
import random, sys
from collections import deque
def moves(P, adj):
    f = P[0]
    for i in range(2, len(P)):
        if P[i] in adj[f]:
            yield P[i-1::-1] + P[i:]
def connected(X, Y, adj, cap=400000):
    if X == Y: return True
    seen = {X}; q = deque([X])
    while q:
        P = q.popleft()
        for Q in moves(P, adj):
            if Q == Y: return True
            if Q not in seen:
                seen.add(Q); q.append(Q)
                if len(seen) > cap: return None
    return False
def dirac_min(n, rng):
    adj = {v: set(range(n)) - {v} for v in range(n)}
    E = [(u, v) for u in range(n) for v in range(u+1, n)]; rng.shuffle(E)
    for u, v in E:
        if len(adj[u]) > n//2 and len(adj[v]) > n//2:
            adj[u].discard(v); adj[v].discard(u)
    return adj
def near_bip(n, rng, extra):
    h = n//2; adj = {v: set() for v in range(n)}
    perm = list(range(n)); rng.shuffle(perm); W = perm[:h]; U = perm[h:]
    for u in W:
        for v in U: adj[u].add(v); adj[v].add(u)
    for _ in range(extra):
        side = W if rng.random() < .5 else U
        u, v = rng.sample(side, 2); adj[u].add(v); adj[v].add(u)
    return adj
def rand_ham_path_end(adj, b, rng, n, tries=2000):
    for _ in range(tries):
        P = [b]; used = {b}
        while len(P) < n:
            c = [v for v in adj[P[-1]] if v not in used]
            if not c: break
            v = rng.choice(c); P.append(v); used.add(v)
        if len(P) == n: return tuple(reversed(P))
    return None
def scramble(P, adj, rng, steps=60):
    for _ in range(steps):
        M = list(moves(P, adj))
        if M: P = rng.choice(M)
    return P
def main(n, trials, seed, mode):
    rng = random.Random(seed); stats = {}
    done = 0
    while done < trials:
        adj = dirac_min(n, rng) if mode == 'min' else near_bip(n, rng, rng.randint(0, 3))
        if min(len(adj[v]) for v in adj) < n//2: continue
        b = rng.randrange(n)
        X = rand_ham_path_end(adj, b, rng, n)
        if X is None: continue
        X = scramble(X, adj, rng)
        cands = []
        for p in range(1, n-1):
            for k in range(2, n-1-p):
                t = n-1-p-k
                if t < 2: continue
                if X[p-1] in adj[X[p+k-1]] and X[p] in adj[X[p+k]]:
                    cands.append((p, k, t))
        if not cands: continue
        p, k, t = rng.choice(cands)
        Y = X[:p] + X[p:p+k][::-1] + X[p+k:]
        res = None
        for j in range(1, t+2):
            keep = n - 1 - (t - j) if j <= t else n   # prefix length kept: positions 0..p+k+j-1
            L = p + k + j if j <= t else n
            sub = set(X[:L]); a2 = {v: adj[v] & sub for v in sub}
            r = connected(X[:L], Y[:L], a2)
            if r is None: res = ('cap', j); break
            if r: res = j; break
        key = (t, res); stats[key] = stats.get(key, 0) + 1; done += 1
    for key in sorted(stats, key=str): print(mode, 'n', n, 't,minj', key, stats[key])
if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
