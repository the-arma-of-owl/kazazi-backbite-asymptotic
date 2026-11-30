"""Random type-b anchored 2-opt instances Z=(F,M,b), Z'=(F,M^R,b) in Dirac graphs.
F = 0..p-1 (f=0, w=p-1), M = p..p+k-1, b = n-1.  Required: path edges, w~mk, b~m1.
Classify: 'easy' if F-rotations (fixed end w, targets in F) reach a front in N(b)|N(m1)|N(mk);
'twin' if the G_M-BFS (block M rigid, mu ~ D) brings mu to the front; else 'hard'."""
import random, sys, itertools, subprocess
from collections import deque

def make(n, p, k, rng, dens=0.0, force_bad=True):
    adj = [set() for _ in range(n)]
    def add(a, b):
        if a != b: adj[a].add(b); adj[b].add(a)
    Z = list(range(p)) + list(range(p, p+k)) + [n-1]
    for a, b in zip(Z, Z[1:]): add(a, b)
    w, m1, mk, b = p-1, p, p+k-1, n-1
    add(w, mk); add(b, m1)
    forb = set()
    if force_bad:
        # f=0 not adjacent to b, m1, mk; f adjacent to some interior m
        for x in (b, m1, mk):
            if x != 0: forb.add(frozenset((0, x)))
        if k >= 3:
            add(0, rng.randrange(p+1, p+k-1))
    for a in range(n):
        for c in range(a+1, n):
            if frozenset((a, c)) in forb: continue
            if rng.random() < dens: add(a, c)
    h = (n+1)//2
    # greedy random completion to min degree >= ceil(n/2)
    tries = 0
    while min(len(s) for s in adj) < h:
        tries += 1
        if tries > 100000: return None
        lows = [v for v in range(n) if len(adj[v]) < h]
        v = rng.choice(lows)
        cands = [u for u in range(n) if u != v and u not in adj[v] and frozenset((u, v)) not in forb]
        if not cands: return None
        # prefer low-degree partners
        cands.sort(key=lambda u: len(adj[u]) + rng.random())
        add(v, cands[0])
    return adj

def easy(adj, n, p, k):
    b, m1, mk, w = n-1, p, p+k-1, p-1
    good = adj[b] | adj[m1] | adj[mk]
    F = list(range(p))
    seen = {tuple(F)}; dq = deque([tuple(F)])
    while dq:
        P = dq.popleft()
        if P[0] in good: return True
        f = P[0]
        for j in range(2, len(P)):
            if P[j] in adj[f]:
                Q = P[:j][::-1] + P[j:]
                if Q not in seen: seen.add(Q); dq.append(Q)
    return False

def twin(adj, n, p, k, cap=2000000):
    """BFS in R_b(G_M): mu = vertex 'M'; mu ~ x iff x ~ m1 and x ~ mk. Returns True if mu reaches the front."""
    b, m1, mk = n-1, p, p+k-1
    D = adj[m1] & adj[mk]
    V = list(range(p)) + ['M'] + [b]
    def nb(x, y):
        if x == 'M': return y in D
        if y == 'M': return x in D
        return y in adj[x]
    start = tuple(range(p)) + ('M', b)
    seen = {start}; dq = deque([start])
    while dq:
        P = dq.popleft()
        if P[0] == 'M': return True
        f = P[0]
        for j in range(2, len(P)):
            if nb(f, P[j]):
                Q = P[:j][::-1] + P[j:]
                if Q not in seen:
                    seen.add(Q); dq.append(Q)
                    if len(seen) > cap: return None
    return False

def rbwalk(adj, n, P0, P1, cap=20000000):
    s = '%d\n' % n + '\n'.join(''.join('1' if j in adj[i] else '0' for j in range(n)) for i in range(n)) + '\n'
    s += ' '.join(map(str, P0)) + '\n' + ' '.join(map(str, P1)) + '\n'
    r = subprocess.run(['./rbwalk', str(cap)], input=s, capture_output=True, text=True)
    return r.stdout

if __name__ == '__main__':
    n, p, k, trials, seed = map(int, sys.argv[1:6])
    dens = float(sys.argv[6]) if len(sys.argv) > 6 else 0.0
    rng = random.Random(seed)
    stats = {'easy': 0, 'twin': 0, 'hard': 0, 'none': 0}
    for t in range(trials):
        adj = make(n, p, k, rng, dens)
        if adj is None: stats['none'] += 1; continue
        if easy(adj, n, p, k): stats['easy'] += 1; continue
        tw = twin(adj, n, p, k)
        if tw: stats['twin'] += 1; continue
        stats['hard'] += 1
        Z = list(range(p)) + list(range(p, p+k)) + [n-1]
        Zp = list(range(p)) + list(range(p+k-1, p-1, -1)) + [n-1]
        print('HARD instance', t, 'twin=', tw)
        for v in range(n): print('  ', v, sorted(adj[v]))
        print(rbwalk(adj, n, Z, Zp))
        sys.stdout.flush()
    print(stats)
