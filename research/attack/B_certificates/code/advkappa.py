"""adversarial search: Dirac models of a world maximising kappa (min #X-edges broken on an R_b walk)."""
import random, subprocess, sys
from worldgen import pure_worlds
from models import instantiate, fmt_model
def kappa(m, smax=8):
    out = subprocess.run(['./minbreak', str(smax)], input=fmt_model(m)+'\n', capture_output=True, text=True).stdout
    for l in out.split('\n'):
        if l.startswith('kappa'): return int(l.split('=')[1].split()[0])
    return None
def search(W, lens, rng, iters=300):
    n, Xv, Xpv, req, non = instantiate(W, lens)
    need = (n+1)//2
    adj = [set() for _ in range(n)]
    for e in req:
        a, b = tuple(e); adj[a].add(b); adj[b].add(a)
    free = [frozenset((a, b)) for a in range(n) for b in range(a+1, n) if frozenset((a,b)) not in req and frozenset((a,b)) not in non]
    rng.shuffle(free)
    for e in free:
        a, b = tuple(e)
        if len(adj[a]) < need or len(adj[b]) < need: adj[a].add(b); adj[b].add(a)
    def ok(): return min(len(s) for s in adj) >= need
    if not ok(): return None
    best = kappa((n, adj, Xv, Xpv)); bestadj = [set(s) for s in adj]
    for it in range(iters):
        # move: swap an optional edge for another (keep delta)
        cur = [set(s) for s in bestadj]
        opt_in = [e for e in free if tuple(e)[1] in cur[tuple(e)[0]]]
        opt_out = [e for e in free if tuple(e)[1] not in cur[tuple(e)[0]]]
        e1 = rng.choice(opt_in) if opt_in else None
        e2 = rng.choice(opt_out) if opt_out else None
        if e2: a, b = tuple(e2); cur[a].add(b); cur[b].add(a)
        if e1:
            a, b = tuple(e1); cur[a].discard(b); cur[b].discard(a)
        if min(len(s) for s in cur) < need: continue
        k = kappa((n, cur, Xv, Xpv))
        if k is None: continue
        if k == -1: k = 99
        if k >= best:
            best = k; bestadj = cur
    return best, (n, bestadj, Xv, Xpv)
if __name__ == '__main__':
    idx = int(sys.argv[1]); L = int(sys.argv[2]); seeds = int(sys.argv[3])
    W = pure_worlds(2)[idx]
    print(W)
    segs = [i for i, k in enumerate(W.kinds) if k == 'S']
    for sd in range(seeds):
        rng = random.Random(sd)
        lens = {i: L for i in segs}
        r = search(W, lens, rng, iters=int(sys.argv[4]) if len(sys.argv) > 4 else 200)
        if r: print('seed', sd, 'n', r[1][0], 'max kappa found', r[0], flush=True)
