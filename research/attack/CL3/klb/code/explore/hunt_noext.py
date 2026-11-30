"""Local search for type-b 2-opt instances where neither base cases nor (block) extraction apply
at any F-rotation front.  Then test R_b connectivity of Z, Z' by BFS."""
import random, sys
from collections import deque
from gen2opt_adv import make_adv
from gen2opt import rbwalk

def fronts(adj, F):
    seen = {F}; dq = deque([F]); out = []
    while dq:
        P = dq.popleft(); out.append(P); f = P[0]
        for j in range(2, len(P)):
            if P[j] in adj[f]:
                Q = P[:j][::-1] + P[j:]
                if Q not in seen: seen.add(Q); dq.append(Q)
    return out

def score(adj, n, p, k):
    b = n-1; M = list(range(p, p+k)); m1, mk = M[0], M[-1]
    good = adj[b] | adj[m1] | adj[mk]
    Fs = fronts(adj, tuple(range(p)))
    fr = set(P[0] for P in Fs)
    base = sum(1 for f in fr if f in good)
    ext = 0
    for f in fr:
        A = [i for i in range(1, k-1) if M[i] in adj[f]]
        for i in A:
            for j in A:
                if j >= i and M[j+1] in adj[M[i-1]]: ext += 1
    return base, ext

def required(n, p, k):
    req = set()
    Z = list(range(p)) + list(range(p, p+k)) + [n-1]
    for a, c in zip(Z, Z[1:]): req.add(frozenset((a, c)))
    w, m1, mk, b = p-1, p, p+k-1, n-1
    req.add(frozenset((w, mk))); req.add(frozenset((b, m1)))
    return req

def hunt(n, p, k, rng, iters=20000):
    adj = None
    while adj is None: adj = make_adv(n, p, k, rng, 0.1)
    req = required(n, p, k); h = (n+1)//2
    b = n-1; special = {b, p, p+k-1}
    forb = set(frozenset((x, s)) for x in range(p-1) for s in special)
    cur = score(adj, n, p, k); curv = cur[0]*100 + cur[1]
    for it in range(iters):
        if curv == 0: return adj
        a, c = rng.sample(range(n), 2); e = frozenset((a, c))
        if e in req or e in forb: continue
        if c in adj[a]:
            if len(adj[a]) <= h or len(adj[c]) <= h: continue
            adj[a].discard(c); adj[c].discard(a); undo = ('add', a, c)
        else:
            adj[a].add(c); adj[c].add(a); undo = ('rem', a, c)
        s = score(adj, n, p, k); v = s[0]*100 + s[1]
        if v <= curv or rng.random() < 0.02:
            cur, curv = s, v
        else:
            if undo[0] == 'add': adj[a].add(c); adj[c].add(a)
            else: adj[a].discard(c); adj[c].discard(a)
    return None

if __name__ == '__main__':
    n, p, k, tries, seed = map(int, sys.argv[1:6])
    rng = random.Random(seed); found = 0
    for t in range(tries):
        adj = hunt(n, p, k, rng)
        if adj is None: continue
        found += 1
        F = list(range(p)); M = list(range(p, p+k)); b = n-1
        out = rbwalk(adj, n, F + M + [b], F + M[::-1] + [b], 40000000)
        print('NOEXT instance', t, 'degrees', [len(adj[v]) for v in range(n)])
        for v in range(n): print('  ', v, sorted(adj[v]))
        print(out); sys.stdout.flush()
    print('found', found, 'of', tries)
