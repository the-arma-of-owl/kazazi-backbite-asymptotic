"""Adversarial type-b 2-opt instances where F-w avoids {b, m1, mk} AND M has no chords (only path edges)."""
import random, sys
from reduce2opt import resolve
from gen2opt import rbwalk
def make_nc(n, p, k, rng, extra=0.1, chordp=0.0):
    adj = [set() for _ in range(n)]
    def add(a, c):
        if a != c: adj[a].add(c); adj[c].add(a)
    Z = list(range(p)) + list(range(p, p+k)) + [n-1]
    for a, c in zip(Z, Z[1:]): add(a, c)
    w, m1, mk, b = p-1, p, p+k-1, n-1
    add(w, mk); add(b, m1)
    special = {b, m1, mk}
    forb = set(frozenset((x, s)) for x in range(p-1) for s in special)
    Mset = set(range(p, p+k))
    for a in Mset:
        for c in Mset:
            if a < c and abs(a-c) > 1 and a not in (p, p+k-1) and c not in (p, p+k-1) and rng.random() >= chordp: forb.add(frozenset((a, c)))
    allowed = [(a, c) for a in range(n) for c in range(a+1, n) if frozenset((a, c)) not in forb]
    rng.shuffle(allowed)
    for a, c in allowed:
        if rng.random() < extra: add(a, c)
    h = (n+1)//2
    for it in range(100000):
        lows = [v for v in range(n) if len(adj[v]) < h]
        if not lows: return adj
        v = rng.choice(lows)
        cands = [u for u in range(n) if u != v and u not in adj[v] and frozenset((u, v)) not in forb]
        if not cands: return None
        cands.sort(key=lambda u: len(adj[u]) + 2*rng.random())
        add(v, cands[0])
    return None
if __name__ == '__main__':
    n, p, k, trials, seed = map(int, sys.argv[1:6]); extra = float(sys.argv[6]); chordp = float(sys.argv[7])
    rng = random.Random(seed); res = {}; shown = 0
    for t in range(trials):
        adj = make_nc(n, p, k, rng, extra, chordp)
        if adj is None: res['none'] = res.get('none', 0) + 1; continue
        F = tuple(range(p)); M = tuple(range(p, p+k)); b = n-1
        r = resolve(adj, F, M, b)
        key = 'unresolved' if r is None else r.split('>')[0].split('(')[0]
        res[key] = res.get(key, 0) + 1
        if r is None and shown < 2:
            shown += 1
            Z = list(F) + list(M) + [b]; Zp = list(F) + list(M[::-1]) + [b]
            print('UNRESOLVED', t); [print('  ', v, sorted(adj[v])) for v in range(n)]
            print(rbwalk(adj, n, Z, Zp, 30000000))
    print(res)
