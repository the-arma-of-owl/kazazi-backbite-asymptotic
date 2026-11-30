"""dreplay_pw.py -- per-world semantic replay: for EVERY world of the release list, build random concrete
models (Dirac F = H'+b, b universal) of its first abstract configuration (segments of length 1, the most
degenerate case for port identification) and replay its certificate with dreplay.replay (genuine backbites,
child found by brute-force matching).  usage: dreplay_pw.py seed models_per_world worlds.pkl certs.json [lo hi]"""
import sys, json, random, pickle, os
sys.path.insert(0, '/home/user/matematik/kazazi/attack/D_deficient/code')
import dreplay
from dreplay import neigh, exits, world_with_assignment, replay, STATS
seed, K = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed)
cfgs = pickle.load(open(sys.argv[3], 'rb'))          # world key -> (n, m, j, c1, c2)
certs = {}
for root in json.load(open(sys.argv[4]))['roots']:
    rw = root['world']
    certs[(rw[0], tuple(rw[1]), tuple(sorted(tuple(sorted(e)) for e in rw[2])), tuple(sorted(tuple(sorted(e)) for e in rw[3])))] = root
keys = sorted(cfgs)
if os.environ.get('ONLYNEW'):
    oldk = set()
    for root in json.load(open(os.environ['ONLYNEW']))['roots']:
        rw = root['world']
        oldk.add((rw[0], tuple(rw[1]), tuple(sorted(tuple(sorted(e)) for e in rw[2])), tuple(sorted(tuple(sorted(e)) for e in rw[3]))))
    keys = [k for k in keys if k not in oldk]
    print('new worlds to replay:', len(keys), flush=True)
lo, hi = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, len(keys))
out = {'ok': 0, 'FAIL': 0, 'nocert': 0, 'mismatch': 0}
for wi in range(lo, min(hi, len(keys))):
    key = keys[wi]; n, m, j, c1, c2 = cfgs[key]
    root = certs.get(key)
    if root is None: out['nocert'] += 1; print('NOCERT', wi, key); continue
    n0, m0, j0, c10, c20 = n, m, j, c1, c2
    for t in range(K):
        dens = 0
        n, m, j, c1, c2 = n0, m0, j0, c10, c20
        if os.environ.get('INFLATE') == '1':
            # expand every unnamed run (segment) of the first realisation to a random length 1..4 (Lemma 4.6)
            Pold = list(range(1, n + 1))
            Ppold = list(range(j - 1, 0, -1)) + list(range(j, n + 1))
            sq = lambda S, k: S[k-1]
            q2o = next(k + 1 for k in range(n - 1) if {Ppold[k], Ppold[k+1]} == {m, m + 1})
            def cnd(S, q, c):
                if c < q: return [(sq(S, q+1), sq(S, c+1))] + ([(sq(S, q), sq(S, c))] if c >= 1 else [])
                return [(sq(S, q), sq(S, c)), (sq(S, q+1), sq(S, c+1))]
            named = {m, m + 1, 1, j, n, j - 1} | {z for h in ([(1, j)] + cnd(Pold, m, c1) + cnd(Ppold, q2o, c2)) for z in h}
            newlab = []; mp = {}
            for w in Pold:
                if w in named: mp[w] = len(newlab); newlab.append(w)
                else:
                    L = rng.randint(1, 4)
                    for _ in range(L): newlab.append(None)
            nn = len(newlab); posn = {w: mp[w] + 1 for w in named}
            m2, j2 = posn[m], posn[j]
            c12 = 0 if c1 == 0 else posn[Pold[c1 - 1]]
            Ppn = list(range(j2 - 1, 0, -1)) + list(range(j2, nn + 1))
            if c2 == 0: c22 = 0
            else:
                tgt = posn[Ppold[c2 - 1]]; c22 = Ppn.index(tgt) + 1
            n, m, j, c1, c2 = nn, m2, j2, c12, c22
        # vertices 0..n-1 = positions 1..n ; b = n-1
        P = list(range(n)); b = n - 1; u, v = P[m-1], P[m]
        adj = [0] * n
        def add(x, y):
            adj[x] |= 1 << y; adj[y] |= 1 << x
        for k in range(n - 1):
            if k + 1 != m: add(P[k], P[k+1])
        for x in range(n - 1): add(x, b)
        Pp = P[:j-1][::-1] + P[j-1:]
        q2 = next(k + 1 for k in range(n - 1) if {Pp[k], Pp[k+1]} == {u, v})
        s = lambda S, k: S[k-1]
        def conds(S, q, c):
            if c < q: return [(s(S, q+1), s(S, c+1))] + ([(s(S, q), s(S, c))] if c >= 1 else [])
            return [(s(S, q), s(S, c)), (s(S, q+1), s(S, c+1))]
        hyps = [(P[0], P[j-1])] + conds(P, m, c1) + conds(Pp, q2, c2)
        for x, y in hyps: add(x, y)
        assert not neigh(adj, u, v)
        if os.environ.get('ORE') == '1':
            import oregraphs
            dens = rng.choice([0.0, 0.05, 0.15, 0.3])
            for x in range(n - 1):
                for y in range(x + 1, n - 1):
                    if {x, y} != {u, v} and rng.random() < dens: add(x, y)
            small = set(rng.sample([x for x in range(n - 1)], 1))
            ok = oregraphs.repair(adj, range(n), n, rng, small, forbid={frozenset((u, v))})
            req = {frozenset((P[k], P[k+1])) for k in range(n - 1) if k + 1 != m} | {frozenset(h) for h in hyps} | {frozenset((x, b)) for x in range(n - 1)}
            if ok and rng.random() < 0.5: oregraphs.prune(adj, range(n), n, rng, keep=req)
            if not ok or not oregraphs.sigma2_ok(adj, range(n), n) or neigh(adj, u, v): out['mismatch'] += 0; continue
            STATS['smalldeg'] = STATS.get('smalldeg', 0) + (min(bin(adj[x]).count('1') for x in range(n)) * 2 < n)
            dens = None
        # random extra edges, then fill to Dirac (never uv)
        if dens is not None: dens = rng.choice([0.0, 0.1, 0.3, 0.6])
        for x in range(n - 1):
            for y in range(x + 1, n - 1):
                if dens is not None and {x, y} != {u, v} and rng.random() < dens: add(x, y)
        for _ in range(10 * n * n if dens is not None else 0):
            low = [x for x in range(n) if bin(adj[x]).count('1') * 2 < n]
            if not low: break
            x = rng.choice(low)
            cand = [y for y in range(n - 1) if y != x and not neigh(adj, x, y) and {x, y} != {u, v}]
            if not cand: break
            add(x, rng.choice(cand))
        if dens is not None and any(bin(adj[x]).count('1') * 2 < n for x in range(n)): continue
        ex1 = exits(P, m, adj); ex2 = exits(Pp, q2, adj)
        if c1 not in ex1 or c2 not in ex2: out['mismatch'] += 1; print('EXIT MISSING', wi, (n, m, j, c1, c2)); continue
        X, Xp = ex1[c1], ex2[c2]
        posP = {w: k+1 for k, w in enumerate(P)}
        fX = set(P[k-1] for k in (range(c1+1, m+1) if c1 < m else range(m+1, c1+1)))
        fXp = set(Pp[k-1] for k in (range(c2+1, q2+1) if c2 < q2 else range(q2+1, c2+1)))
        rel = {w: (-1 if w in fX else 1) * (-1 if posP[w] <= j-1 else 1) * (-1 if w in fXp else 1) for w in P}
        got = None
        for (XX, XXp) in ((X, Xp), (Xp, X)):
            k2, assign = world_with_assignment(P, m, j, c1, c2, XX, XXp, adj, hyps, u, v, b, rel)
            if k2 == key: got = (assign, XX, XXp); break
        if got is None: out['mismatch'] += 1; print('MISMATCH world', wi); continue
        assign, XX, XXp = got
        try:
            replay(root['cert'], assign, XX, XXp, adj, n, b); out['ok'] += 1
        except AssertionError as ex:
            out['FAIL'] += 1; print('FAIL world', wi, 'cfg', (n, m, j, c1, c2), ex, flush=True)
    if wi % 500 == 0: print('progress', wi, out, flush=True)
print('per-world replay', out, {k: v for k, v in STATS.items() if not isinstance(v, dict)})
