"""Twin statement (T) in the KD class: H of odd order m with delta >= (m-1)/2 (near-extremal: K_{Q,P}, |P| = |Q|+1,
plus a few random edges). For Hamiltonian paths X = (A, B, v), X' = (A, B^R, v), check connectivity in R_v(H)."""
import random, sys
from collections import Counter
from gen2opt import rbwalk
def ham_path_end(adj, m, v, rng, tries=2000):
    for _ in range(tries):
        start = rng.randrange(m)
        if start == v: continue
        path = [start]; used = {start}
        while len(path) < m - 1:
            cands = [y for y in adj[path[-1]] if y not in used and y != v]
            if not cands: break
            y = rng.choice(cands); path.append(y); used.add(y)
        if len(path) == m - 1 and v in adj[path[-1]]: return path + [v]
    return None
if __name__ == '__main__':
    m, trials, seed, pin = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    rng = random.Random(seed); C = Counter()
    for t in range(trials):
        q = (m - 1) // 2; Q = list(range(q)); P = list(range(q, m))
        adj = [set() for _ in range(m)]
        for x in Q:
            for y in P: adj[x].add(y); adj[y].add(x)
        for i in range(m):
            for j in range(i + 1, m):
                if rng.random() < pin and j not in adj[i]: adj[i].add(j); adj[j].add(i)
        v = rng.choice(P)
        X = ham_path_end(adj, m, v, rng)
        if X is None: C['nopath'] += 1; continue
        opts = [a for a in range(1, m - 2) if X[a - 1] in adj[X[m - 2]] and X[a] in adj[v]]
        if not opts: C['notwin'] += 1; continue
        a = rng.choice(opts); Xp = X[:a] + X[a:m - 1][::-1] + [v]
        out = rbwalk(adj, m, X, Xp, 4000000)
        C[out.split('\n')[0].split(' explored')[0][:12]] += 1
    print(dict(C))
