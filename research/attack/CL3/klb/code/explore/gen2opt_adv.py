"""Adversarial type-b 2-opt instances: vertices of F other than w avoid b, m1, mk entirely,
so F-rotations can never directly reach N(b)|N(m1)|N(mk) except through w."""
import random, sys
from gen2opt import easy, twin, rbwalk

def make_adv(n, p, k, rng, extra=0.3):
    adj = [set() for _ in range(n)]
    def add(a, c):
        if a != c: adj[a].add(c); adj[c].add(a)
    Z = list(range(p)) + list(range(p, p+k)) + [n-1]
    for a, c in zip(Z, Z[1:]): add(a, c)
    w, m1, mk, b = p-1, p, p+k-1, n-1
    add(w, mk); add(b, m1)
    special = {b, m1, mk}
    forb = set(frozenset((x, s)) for x in range(p-1) for s in special)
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
    n, p, k, trials, seed = map(int, sys.argv[1:6]); extra = float(sys.argv[6]) if len(sys.argv) > 6 else 0.2
    show = int(sys.argv[7]) if len(sys.argv) > 7 else 2
    rng = random.Random(seed)
    stats = {'easy': 0, 'twin': 0, 'hard': 0, 'none': 0}
    shown = 0
    for t in range(trials):
        adj = make_adv(n, p, k, rng, extra)
        if adj is None: stats['none'] += 1; continue
        if easy(adj, n, p, k): stats['easy'] += 1; continue
        tw = twin(adj, n, p, k)
        if tw: stats['twin'] += 1; continue
        stats['hard'] += 1
        if shown < show:
            shown += 1
            Z = list(range(p)) + list(range(p, p+k)) + [n-1]
            Zp = list(range(p)) + list(range(p+k-1, p-1, -1)) + [n-1]
            print('HARD instance', t, 'twin=', tw)
            for v in range(n): print('  ', v, sorted(adj[v]))
            print(rbwalk(adj, n, Z, Zp))
            sys.stdout.flush()
    print(stats)
