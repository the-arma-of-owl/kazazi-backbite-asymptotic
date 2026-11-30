"""dworlds.py -- INDEPENDENT generator (attack D audit) of the universal-anchor anchored Key-Lemma worlds.
Written from the mathematical definitions only (does not import any of B's code).

Configuration at order n (vertices 1..n, P = (1,...,n), anchor b = n, universal in F):
  e = (m, m+1), 1 <= m <= n-2 (e not incident to b), u = m, v = m+1, u !~ v in F.
  front move with target p_j: 2 <= j <= n, j != m+1, p_1 ~ p_j in F (j = 2 needs m != 1).
  P' = (j-1, j-2, ..., 1, j, j+1, ..., n).
  anchored exit of a sequence S (1-indexed) whose non-edge occupies positions (q, q+1):
     c in [0, n-1], c != q;
     c < q : S[q+1] ~ S[c+1] and (c >= 1 => S[q] ~ S[c]);  E_c = S[1..c] S[q..c+1 reversed] S[q+1..n]
     c > q : S[q] ~ S[c] and S[q+1] ~ S[c+1];             E_c = S[1..q] S[c..q+1 reversed] S[c+1..n]
  X = E_{c1}(P), X' = E_{c2}(P').
Facts valid in every model: consecutive P-pairs other than e are F-edges; p_1 ~ p_j; exit conditions;
b ~ everything; u !~ v.
Named vertices: u, v, p_1, p_j, b, and every vertex occurring in an exit condition.
World: items = named vertices (points) and maximal runs of consecutive unnamed P-vertices (segments),
in X-order; X' = signed item sequence (segment sign = relative traversal direction X' vs X);
E = known adjacent point pairs = facts among points + consecutive point pairs of X and X';
N = {uv}.  Key = (kinds, xp, sorted E, sorted N); canonical = min over the X <-> X' swap.
Signed items: s >= 0 forward, s < 0 encodes ~i = -i-1 (reversed).
"""
import sys, random, os
SYMDIFF = os.environ.get('SYMDIFF') == '1'
BMATCH = os.environ.get('BMATCH') == '1'

def exit_of(S, q, c):
    """S: tuple (1-indexed via S[k-1]); non-edge at positions q,q+1. returns (conds, path, revset) or None.
    revset = set of vertices whose traversal direction is flipped relative to S."""
    n = len(S)
    if c == q or c < 0 or c > n - 1: return None
    s = lambda k: S[k-1]
    if c < q:
        conds = [(s(q+1), s(c+1))] + ([(s(q), s(c))] if c >= 1 else [])
        path = [s(k) for k in range(1, c+1)] + [s(k) for k in range(q, c, -1)] + [s(k) for k in range(q+1, n+1)]
        flipped = {s(k) for k in range(c+1, q+1)}
    else:
        conds = [(s(q), s(c)), (s(q+1), s(c+1))]
        path = [s(k) for k in range(1, q+1)] + [s(k) for k in range(c, q, -1)] + [s(k) for k in range(c+1, n+1)]
        flipped = {s(k) for k in range(q+1, c+1)}
    return conds, tuple(path), flipped

def configs(n):
    P = tuple(range(1, n+1)); b = n
    for m in range(1, n-1):           # e = (m, m+1), m+1 <= n-1
        u, v = m, m+1; e = frozenset((u, v))
        for j in range(2, n+1):
            if j == m+1: continue
            if j == 2 and m == 1: continue
            Pp = tuple(list(range(j-1, 0, -1)) + list(range(j, n+1)))
            flipP = set(range(1, j))      # vertices reversed in P' relative to P
            # position of e in P'
            pos = {w: k+1 for k, w in enumerate(Pp)}
            q2 = min(pos[u], pos[v]); assert abs(pos[u]-pos[v]) == 1
            for c1 in range(0, n):
                r1 = exit_of(P, m, c1)
                if r1 is None: continue
                for c2 in range(0, n):
                    r2 = exit_of(Pp, q2, c2)
                    if r2 is None: continue
                    hyps = [(1, j)] + r1[0] + r2[0]
                    if any(a == bb or frozenset((a, bb)) == e for a, bb in hyps): continue
                    yield dict(n=n, m=m, j=j, c1=c1, c2=c2, X=r1[1], Xp=r2[1],
                               dirX={w: (-1 if w in r1[2] else 1) for w in P},
                               dirXp={w: ((-1 if w in flipP else 1) * (-1 if w in r2[2] else 1)) for w in P},
                               hyps=hyps, u=u, v=v, b=b)

def world_of(cfg, swap=False):
    n = cfg['n']; u, v, b = cfg['u'], cfg['v'], cfg['b']
    X, Xp = cfg['X'], cfg['Xp']; dX, dXp = cfg['dirX'], cfg['dirXp']
    if swap: X, Xp, dX, dXp = Xp, X, dXp, dX
    named = {u, v, 1, cfg['j'], b}
    for a, bb in cfg['hyps']: named.add(a); named.add(bb)
    if SYMDIFF:   # also name every endpoint of an edge in the symmetric difference E(X) ^ E(X')
        EX = {frozenset(z) for z in zip(X, X[1:])}; EXp = {frozenset(z) for z in zip(Xp, Xp[1:])}
        for z in EX ^ EXp: named |= set(z)
    facts = set(frozenset(h) for h in cfg['hyps'])
    # BMATCH=1: record P-edges / b-edges only among the configuration-named vertices (B's convention);
    # otherwise among all named vertices (more facts = stronger world, still true in every model).
    base_named = {u, v, 1, cfg['j'], b} | {z for h in cfg['hyps'] for z in h}
    fn = base_named if BMATCH else named
    for k in range(1, n):
        if k != cfg['m'] and k in fn and k+1 in fn: facts.add(frozenset((k, k+1)))
    for w in fn:
        if w != b: facts.add(frozenset((w, b)))
    # items: runs in P of unnamed vertices; points = named
    run_of = {}; runs = []
    k = 1
    while k <= n:
        if k in named: k += 1; continue
        r = []
        while k <= n and k not in named: r.append(k); k += 1
        for w in r: run_of[w] = len(runs)
        runs.append(r)
    # item list in X order
    items = []; seen_run = set(); item_of_vertex = {}
    t = 0
    while t < n:
        w = X[t]
        if w in named:
            item_of_vertex[w] = len(items); items.append(('P', w)); t += 1
        else:
            ri = run_of[w]; L = len(runs[ri])
            seg = X[t:t+L]
            assert set(seg) == set(runs[ri]), 'run not contiguous in X'
            for z in seg: item_of_vertex[z] = len(items)
            items.append(('S', ri)); t += L
    kinds = ''.join(kd for kd, _ in items)
    # X' as signed items
    xp = []; t = 0
    while t < n:
        w = Xp[t]; i = item_of_vertex[w]
        if kinds[i] == 'P': xp.append(i); t += 1; continue
        ri = items[i][1]; L = len(runs[ri])
        seg = Xp[t:t+L]; assert set(seg) == set(runs[ri]), 'run not contiguous in Xp'
        rel = {dX[z] * dXp[z] for z in runs[ri]}
        assert len(rel) == 1
        rel = rel.pop()
        if L >= 2:   # consistency with actual order
            fwd_in_X = [z for z in X if z in runs[ri]]
            assert (list(seg) == fwd_in_X) == (rel == 1), 'direction mismatch'
        xp.append(i if rel == 1 else -i-1); t += L
    pid = {w: i for i, (kd, w) in enumerate(items) if kd == 'P'}
    E = set()
    for f in facts:
        a, bb = tuple(f); E.add(tuple(sorted((pid[a], pid[bb]))))
    # consecutive point pairs in X and X'
    for seq in (list(range(len(items))), [s if s >= 0 else -s-1 for s in xp]):
        for a, bb in zip(seq, seq[1:]):
            if kinds[a] == 'P' and kinds[bb] == 'P': E.add(tuple(sorted((a, bb))))
    N = {tuple(sorted((pid[u], pid[v])))}
    return (kinds, tuple(xp), tuple(sorted(E)), tuple(sorted(N)))

def canon(cfg):
    a = world_of(cfg, False); bb = world_of(cfg, True)
    return min(a, bb)

def all_worlds(nmax, nmin=4):
    out = {}
    for n in range(nmin, nmax+1):
        for cfg in configs(n):
            k = canon(cfg)
            if k not in out: out[k] = (n, cfg['m'], cfg['j'], cfg['c1'], cfg['c2'])
    return out

def parse_B_line(l):
    t = l.split(); r = int(t[0]); kinds = t[1]; xp = tuple(map(int, t[2:2+r])); p = 2 + r
    ne = int(t[p]); p += 1; E = [tuple(sorted((int(t[p+2*i]), int(t[p+2*i+1])))) for i in range(ne)]; p += 2*ne
    nn = int(t[p]); p += 1; N = [tuple(sorted((int(t[p+2*i]), int(t[p+2*i+1])))) for i in range(nn)]; p += 2*nn
    return (kinds, xp, tuple(sorted(set(E))), tuple(sorted(set(N))))

def configs_fixed(n, m, j, rng):
    P = tuple(range(1, n+1)); u, v = m, m+1; e = frozenset((u, v)); b = n
    Pp = tuple(list(range(j-1, 0, -1)) + list(range(j, n+1))); flipP = set(range(1, j))
    pos = {w: k+1 for k, w in enumerate(Pp)}; q2 = min(pos[u], pos[v])
    c1s = list(range(0, n)); c2s = list(range(0, n)); rng.shuffle(c1s); rng.shuffle(c2s)
    out = []
    for c1 in c1s[:6]:
        r1 = exit_of(P, m, c1)
        if r1 is None: continue
        for c2 in c2s[:6]:
            r2 = exit_of(Pp, q2, c2)
            if r2 is None: continue
            hyps = [(1, j)] + r1[0] + r2[0]
            if any(a == bb or frozenset((a, bb)) == e for a, bb in hyps): continue
            out.append(dict(n=n, m=m, j=j, c1=c1, c2=c2, X=r1[1], Xp=r2[1],
                            dirX={w: (-1 if w in r1[2] else 1) for w in P},
                            dirXp={w: ((-1 if w in flipP else 1) * (-1 if w in r2[2] else 1)) for w in P},
                            hyps=hyps, u=u, v=v, b=b))
    return out

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'gen':
        nmax = int(sys.argv[2])
        prev = 0
        acc = {}
        for n in range(4, nmax+1):
            for cfg in configs(n):
                k = canon(cfg)
                if k not in acc: acc[k] = (n, cfg['m'], cfg['j'], cfg['c1'], cfg['c2'])
            print('n<=%d: %d worlds' % (n, len(acc)), flush=True)
        import pickle
        pickle.dump(acc, open(sys.argv[3], 'wb'))
    elif mode == 'compare':
        import pickle
        mine = pickle.load(open(sys.argv[2], 'rb'))
        theirs = set(parse_B_line(l) for l in open(sys.argv[3]) if l.strip())
        mk = set(mine)
        print('mine', len(mk), 'B', len(theirs), 'common', len(mk & theirs), 'only mine', len(mk - theirs), 'only B', len(theirs - mk))
        for k in list(mk - theirs)[:5]: print('ONLY MINE', k, mine[k])
        for k in list(theirs - mk)[:5]: print('ONLY B', k)
    elif mode == 'random':     # n-independence test: random configurations at large n
        import pickle
        mine = pickle.load(open(sys.argv[2], 'rb')); nlo, nhi, cnt, seed = map(int, sys.argv[3:7])
        rng = random.Random(seed); bad = 0; tot = 0
        for _ in range(cnt):
            n = rng.randint(nlo, nhi)
            m = rng.randint(1, n-2); j = rng.randint(2, n)
            if j == m+1 or (j == 2 and m == 1): continue
            # sample c1, c2 among all values; keep valid
            for cfg in configs_fixed(n, m, j, rng):
                tot += 1
                if canon(cfg) not in mine: bad += 1; print('NEW WORLD at n=%d' % n, cfg['m'], cfg['j'], cfg['c1'], cfg['c2'])
        print('random configs', tot, 'not in list', bad)

