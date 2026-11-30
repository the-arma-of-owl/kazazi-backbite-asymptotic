"""dreplay.py -- SEMANTIC end-to-end replay (attack D audit) of the universal-anchor certificates on concrete
graphs.  Independent of every symbolic case enumeration: at a Lemma-1 split we only use (i) the concrete
crossing lemma (we assert that one of its disjuncts holds in the concrete Dirac graph) and (ii) a direct
search for a child world of which the concrete instance is a model (brute-force assignment of the child's
items to blocks of the concrete X).  At a leaf every step is executed as genuine front backbites of F
(rotation steps are expanded into explicit backbite sequences).  Output: an explicit R_b(F)-walk
X -> X' for every replayed configuration.
usage: dreplay.py seed count nmin nmax cert.json ...
"""
import sys, json, random, itertools, os
sys.path.insert(0, '/home/user/matematik/kazazi/attack/D_deficient/code')
sys.path.insert(0, '.')
from dcheck import item, flip

def neigh(adj, a, b): return (adj[a] >> b) & 1

# ---------------- concrete graph generation: F = H' + universal b, delta(F) >= n/2 ----------------
def rand_graph(n, rng):
    b = n - 1; h = n // 2           # need deg_F >= n/2 ; H' vertices need deg_H' >= n/2 - 1
    need = (n + 1) // 2 - 1         # ceil(n/2)-1 inside H'
    p = rng.uniform(0.35, 0.8)
    adj = [0] * n
    for i in range(n - 1):
        for j in range(i + 1, n - 1):
            if rng.random() < p: adj[i] |= 1 << j; adj[j] |= 1 << i
    deg = lambda v: bin(adj[v] & ~(1 << b)).count('1')
    for v in range(n - 1):
        while deg(v) < need:
            cand = [u for u in range(n - 1) if u != v and not neigh(adj, u, v)]
            cand.sort(key=deg); u = rng.choice(cand[:max(1, len(cand) // 2)])
            adj[u] |= 1 << v; adj[v] |= 1 << u
    # prune to near-minimal
    E = [(i, j) for i in range(n - 1) for j in range(i + 1, n - 1) if neigh(adj, i, j)]; rng.shuffle(E)
    for (i, j) in E:
        if rng.random() < 0.85 and deg(i) > need and deg(j) > need:
            adj[i] &= ~(1 << j); adj[j] &= ~(1 << i)
    for v in range(n - 1): adj[v] |= 1 << b; adj[b] |= 1 << v
    assert all(bin(adj[v]).count('1') * 2 >= n for v in range(n))
    return adj

def rand_ham_path_through(adjJ, n, b, u, v, rng, tries=200):
    """random Hamiltonian path of J ending at b that uses edge uv (built backwards from b)"""
    for _ in range(tries):
        path = [b]; used = [1 << b]
        def rec():
            if len(path) == n: return True
            last = path[-1]; c = [x for x in range(n) if not (used[0] >> x) & 1 and neigh(adjJ, last, x)]
            rng.shuffle(c)
            for x in c[:4]:
                path.append(x); used[0] |= 1 << x
                if rec(): return True
                path.pop(); used[0] &= ~(1 << x)
            return False
        if rec():
            P = path[::-1]
            for k in range(n - 1):
                if {P[k], P[k+1]} == {u, v}: return P
    return None

def exits(S, q, adj):
    """anchored exits of S (0-indexed list) with non-edge at 1-indexed positions (q, q+1).  -> {c: path}"""
    n = len(S); s = lambda k: S[k-1]; out = {}
    for c in range(0, n):
        if c == q: continue
        if c < q:
            if not neigh(adj, s(q+1), s(c+1)): continue
            if c >= 1 and not neigh(adj, s(q), s(c)): continue
            out[c] = [s(k) for k in range(1, c+1)] + [s(k) for k in range(q, c, -1)] + [s(k) for k in range(q+1, n+1)]
        else:
            if not (neigh(adj, s(q), s(c)) and neigh(adj, s(q+1), s(c+1))): continue
            out[c] = [s(k) for k in range(1, q+1)] + [s(k) for k in range(c, q, -1)] + [s(k) for k in range(c+1, n+1)]
    return out

# ---------------- world (B's naming / fact conventions) with concrete assignment ----------------
def world_with_assignment(P, m, j, c1, c2, X, Xp, adj, hyps, u, v, b, rel=None):
    n = len(P); pos = {w: k+1 for k, w in enumerate(P)}
    base = {u, v, P[0], P[j-1], b} | {z for h in hyps for z in h}
    named = set(base)
    EX = {frozenset(z) for z in zip(X, X[1:])}; EXp = {frozenset(z) for z in zip(Xp, Xp[1:])}
    for z in EX ^ EXp: named |= set(z)
    facts = set(frozenset(h) for h in hyps)
    for k in range(1, n):
        if k != m and P[k-1] in base and P[k] in base: facts.add(frozenset((P[k-1], P[k])))
    for w in base:
        if w != b: facts.add(frozenset((w, b)))
    # runs of unnamed vertices in P order
    runs = []; run_of = {}; k = 0
    while k < n:
        if P[k] in named: k += 1; continue
        r = []
        while k < n and P[k] not in named: r.append(P[k]); k += 1
        for w in r: run_of[w] = len(runs)
        runs.append(r)
    items = []; t = 0; iv = {}
    while t < n:
        w = X[t]
        if w in named: iv[w] = len(items); items.append(('P', [w])); t += 1
        else:
            L = len(runs[run_of[w]]); blk = X[t:t+L]; assert set(blk) == set(runs[run_of[w]])
            for z in blk: iv[z] = len(items)
            items.append(('S', list(blk))); t += L
    kinds = ''.join(kd for kd, _ in items)
    xp = []; t = 0
    while t < n:
        i = iv[Xp[t]]; kd, blk = items[i]
        if kd == 'P': xp.append(i); t += 1; continue
        L = len(blk); seg = Xp[t:t+L]
        if L >= 2:
            if seg == blk: xp.append(i)
            elif seg == blk[::-1]: xp.append(flip(i))
            else: raise AssertionError('segment not contiguous')
        else:
            # length-1 segment: sign = relative traversal direction of its P-run (block directions)
            xp.append(i if rel[blk[0]] == 1 else flip(i))
        t += L
    pid = {blk[0]: i for i, (kd, blk) in enumerate(items) if kd == 'P'}
    E = set()
    for f in facts:
        a, c = tuple(f); E.add(tuple(sorted((pid[a], pid[c]))))
    for seq in (list(range(len(items))), [item(s) for s in xp]):
        for a, c in zip(seq, seq[1:]):
            if kinds[a] == 'P' and kinds[c] == 'P': E.add(tuple(sorted((a, c))))
    N = {tuple(sorted((pid[u], pid[v])))}
    assign = [blk for kd, blk in items]
    return (kinds, tuple(xp), tuple(sorted(E)), tuple(sorted(N))), assign

def dirsign(X, Xp, w, P, u, v):
    """relative direction (X' vs X) of the P-run containing w, read from a P-neighbour of w that stays
    adjacent to w (both paths keep runs intact; the neighbour across e is excluded)"""
    def d(seq):
        pos = {z: k for k, z in enumerate(seq)}; k = P.index(w)
        for nb, sgn in ((k+1, 1), (k-1, -1)):
            if 0 <= nb < len(P):
                z = P[nb]
                if {z, w} == {u, v}: continue
                if abs(pos[z] - pos[w]) == 1: return sgn * (1 if pos[z] > pos[w] else -1)
        return 1
    return d(X) * d(Xp)

# ---------------- concrete semantics of arrangements ----------------
def concrete(Z, assign):
    out = []
    for s in Z:
        blk = assign[item(s)]
        out += blk if s >= 0 else blk[::-1]
    return out

def is_ham_path(Zc, adj, n, b):
    return len(Zc) == n and len(set(Zc)) == n and Zc[-1] == b and all(neigh(adj, a, c) for a, c in zip(Zc, Zc[1:]))

def front_bb(Zc, k):   # 0-indexed target position k >= 2
    return Zc[:k][::-1] + Zc[k:]

def step_moves(Z1, Z2, adj, n, b):
    """explicit front-backbite sequence from Z1 to Z2 (both Ham paths of F ending at b), for a step that
    is either a single backbite or a rotation of the same cycle of F - b.  Returns #moves or raises."""
    if Z1 == Z2: return 0
    for k in range(2, n):
        if neigh(adj, Z1[0], Z1[k]) and front_bb(Z1, k) == Z2: return 1
    # rotation: both prefixes are cuts of one Hamiltonian cycle of F - b
    pre1 = Z1[:-1]; pre2 = Z2[:-1]
    assert neigh(adj, pre1[0], pre1[-1]), 'step is neither a backbite nor a rotation'
    L = len(pre1)
    cyc = pre1; idx = {x: t for t, x in enumerate(cyc)}
    # check pre2 is a cut of the same cycle
    t0 = idx[pre2[0]]; fw = [cyc[(t0 + t) % L] for t in range(L)]; bw = [cyc[(t0 - t) % L] for t in range(L)]
    assert pre2 == fw or pre2 == bw, 'rotation step between different cycles'
    # BFS over the 2L cut-paths with genuine backbites
    from collections import deque
    start = tuple(Z1); goal = tuple(Z2); prev = {start: None}; dq = deque([start])
    while dq:
        z = dq.popleft()
        if z == goal: break
        zl = list(z)
        for k in (n - 1, n - 2):   # target b (reversal) or the vertex before b
            if k >= 2 and neigh(adj, zl[0], zl[k]):
                y = tuple(front_bb(zl, k))
                if y not in prev: prev[y] = z; dq.append(y)
    assert goal in prev, 'rotation not realised by backbites'
    cnt = 0; z = goal
    while prev[z] is not None: z = prev[z]; cnt += 1
    return cnt

def facts_hold(kinds, E, N, assign, adj):
    for a, c in E:
        if not neigh(adj, assign[a][0], assign[c][0]): return False
    for a, c in N:
        if neigh(adj, assign[a][0], assign[c][0]): return False
    return True

def find_child_assignment(K, Xc, Xpc, adj, parent_assign):
    """search an assignment of the child's items to consecutive blocks of the concrete X (points = single
    vertices) such that X' matches and the facts hold.  Parent block boundaries are tried first."""
    kinds, xp, E, N = K['w'][0], tuple(K['w'][1]), K['w'][2], K['w'][3]
    r = len(kinds); n = len(Xc)
    bounds = set(); t = 0
    for blk in parent_assign: t += len(blk); bounds.add(t)
    res = []
    def rec(i, t, acc, strict):
        if res: return
        if i == r:
            if t != n: return
            if concrete(xp, acc) != Xpc: return
            if not facts_hold(kinds, E, N, acc, adj): return
            res.append(list(acc)); return
        rem_items = r - i
        if n - t < rem_items: return
        if kinds[i] == 'P':
            lens = [1]
        else:
            lens = range(1, n - t - (rem_items - 1) + 1)
        for L in lens:
            if strict:
                # refinement of the parent blocks: a parent boundary may not fall strictly inside a block
                if any(t < q < t + L for q in bounds): continue
            acc.append(Xc[t:t+L]); rec(i + 1, t + L, acc, strict); acc.pop()
            if res: return
    rec(0, 0, [], True)
    if not res: rec(0, 0, [], False)
    return res[0] if res else None

def lemma1_holds(Yc, cv, cpv, adj):
    if neigh(adj, cv, Yc[0]): return True
    if neigh(adj, cpv, Yc[-1]): return True
    return any(neigh(adj, cv, Yc[i+1]) and neigh(adj, cpv, Yc[i]) for i in range(len(Yc) - 1))

def has_finite(nd):
    if nd['t'] == 'finite': return True
    return nd['t'] == 'split' and any(has_finite(k) for k in nd['ch'])

STATS = {'nodes': 0, 'splits': 0, 'leaves': 0, 'moves': 0, 'rot_steps': 0, 'bb_steps': 0}
def replay(node, assign, Xc, Xpc, adj, n, b):
    STATS['nodes'] += 1
    w = node['w']; kinds = w[0]
    assert concrete(range(len(kinds)), assign) == Xc and concrete(w[1], assign) == Xpc, 'assignment mismatch'
    assert facts_hold(kinds, w[2], w[3], assign, adj), 'facts violated'
    t = node['t']
    if t == 'finite': raise AssertionError('finite leaf reached')
    if t == 'name':     # Rule N: the instance must model one of the two naming children (brute-force matching)
        STATS['name_nodes'] = STATS.get('name_nodes', 0) + 1
        for K in node['ch']:
            A2 = find_child_assignment(K, Xc, Xpc, adj, assign)
            if A2 is not None:
                return replay(K, A2, Xc, Xpc, adj, n, b)
        raise AssertionError('NO CHILD MATCHES at a Rule-N node')
    if t == 'leaf':
        STATS['leaves'] += 1
        ch = [concrete(z, assign) for z in node['chain']]
        assert ch[0] == Xc and ch[-1] == Xpc
        for z in ch: assert is_ham_path(z, adj, n, b), 'arrangement is not a Hamiltonian path of F'
        for z1, z2 in zip(ch, ch[1:]):
            mv = step_moves(z1, z2, adj, n, b); STATS['moves'] += mv
            STATS['rot_steps' if mv > 1 else 'bb_steps'] += 1
        return
    STATS['splits'] += 1
    Y = node['Y']; Yc = concrete(Y, assign)
    def tok(x):
        if x == 'F': return Yc[0]
        if x == 'L': return Yc[-1]
        return assign[x][0]
    cv, cpv = tok(node['c']), tok(node['cp'])
    if os.environ.get('ORE') == '1':
        assert node['c'] != node['cp'] and cv != cpv, 'Ore split with c = c\''
        STATS['ore_adj' if neigh(adj, cv, cpv) else 'ore_nonadj'] = STATS.get('ore_adj' if neigh(adj, cv, cpv) else 'ore_nonadj', 0) + 1
        if not neigh(adj, cv, cpv):   # Lemma 1' (degree sum >= n for a non-adjacent pair)
            assert bin(adj[cv]).count('1') + bin(adj[cpv]).count('1') >= n, 'Ore condition fails concretely'
            assert lemma1_holds(Yc, cv, cpv, adj), "Lemma 1' fails concretely"
    else:
        assert lemma1_holds(Yc, cv, cpv, adj), 'Lemma 1 fails concretely (graph not Dirac?)'
    for K in node['ch']:
        A2 = find_child_assignment(K, Xc, Xpc, adj, assign)
        if A2 is not None:
            return replay(K, A2, Xc, Xpc, adj, n, b)
    raise AssertionError('NO CHILD MATCHES the concrete instance at split Y=%s c=%s cp=%s' % (Y, node['c'], node['cp']))

if __name__ == '__main__':
    seed, count, nmin, nmax = map(int, sys.argv[1:5]); rng = random.Random(seed)
    idx = {}
    for fn in sys.argv[5:]:
        for root in json.load(open(fn))['roots']:
            if has_finite(root['cert']): continue      # finite leaves cannot be replayed; nofin_redo covers them
            rw = root['world']; idx.setdefault((rw[0], tuple(rw[1])), []).append(root)
    outcome = {}
    done = 0
    while done < count:
        n = rng.randrange(nmin, nmax + 1)
        if os.environ.get('ORE') == '1':
            import oregraphs
            Hadj = oregraphs.rand_ore_H(n - 1, rng)
            if Hadj is None: continue
            b = n - 1; adj = list(Hadj) + [0]
            for x in range(n - 1): adj[x] |= 1 << b; adj[b] |= 1 << x
            assert oregraphs.sigma2_ok(adj, range(n), n)
            STATS['smalldeg'] = STATS.get('smalldeg', 0) + (min(bin(Hadj[x]).count('1') for x in range(n - 1)) * 2 < n - 2)
        else:
            if n % 2: n += 1           # KU models have even order (b plus odd |H|)
            b = n - 1; adj = rand_graph(n, rng)
        import os
        if os.environ.get('NEG') == 'sparse':
            # delete random edges of H' (graph no longer Dirac): Lemma-1 splits may fail concretely
            for _ in range(n):
                x, y = rng.sample(range(n - 1), 2)
                adj[x] &= ~(1 << y); adj[y] &= ~(1 << x)
        non = [(x, y) for x in range(n - 1) for y in range(x + 1, n - 1) if not neigh(adj, x, y)]
        if not non: continue
        u0, v0 = rng.choice(non)
        adjJ = list(adj); adjJ[u0] |= 1 << v0; adjJ[v0] |= 1 << u0
        P = rand_ham_path_through(adjJ, n, b, u0, v0, rng)
        if P is None: continue
        m = next(k + 1 for k in range(n - 1) if {P[k], P[k+1]} == {u0, v0})
        u, v = P[m-1], P[m]
        js = [jj for jj in range(2, n + 1) if jj != m + 1 and neigh(adj, P[0], P[jj-1])]
        if not js: continue
        j = rng.choice(js)
        Pp = P[:j-1][::-1] + P[j-1:]
        q2 = next(k + 1 for k in range(n - 1) if {Pp[k], Pp[k+1]} == {u, v})
        ex1 = exits(P, m, adj); ex2 = exits(Pp, q2, adj)
        if os.environ.get('NEG') and not (ex1 and ex2): continue
        assert ex1 and ex2, 'Lemma 3_b violated?!'
        c1 = rng.choice(sorted(ex1)); c2 = rng.choice(sorted(ex2))
        X = ex1[c1]; Xp = ex2[c2]
        s = lambda S, k: S[k-1]
        def conds(S, q, c):
            if c < q: return [(s(S, q+1), s(S, c+1))] + ([(s(S, q), s(S, c))] if c >= 1 else [])
            return [(s(S, q), s(S, c)), (s(S, q+1), s(S, c+1))]
        hyps = [(P[0], P[j-1])] + conds(P, m, c1) + conds(Pp, q2, c2)
        # relative traversal direction X' vs X of every vertex (from the construction)
        posP = {w: k+1 for k, w in enumerate(P)}; posPp = {w: k+1 for k, w in enumerate(Pp)}
        fX = set(P[k-1] for k in (range(c1+1, m+1) if c1 < m else range(m+1, c1+1)))
        fXp = set(Pp[k-1] for k in (range(c2+1, q2+1) if c2 < q2 else range(q2+1, c2+1)))
        rel = {w: (-1 if w in fX else 1) * (-1 if posP[w] <= j-1 else 1) * (-1 if w in fXp else 1) for w in P}
        found = None
        for swap in (False, True):
            XX, XXp = (X, Xp) if not swap else (Xp, X)
            key, assign = world_with_assignment(P, m, j, c1, c2, XX, XXp, adj, hyps, u, v, b, rel)
            for root in idx.get((key[0], key[1]), []):
                rw = root['world']
                if set(map(tuple, rw[2])) <= set(key[2]) and set(map(tuple, rw[3])) <= set(key[3]):
                    found = (root, assign, XX, XXp); break
            if found: break
        if not found:
            outcome['NOROOT'] = outcome.get('NOROOT', 0) + 1; done += 1; continue
        root, assign, XX, XXp = found
        def dep(nd): return 0 if nd['t'] != 'split' else 1 + max(dep(k) for k in nd['ch'])
        STATS.setdefault('rootdepth', {}); dd = dep(root['cert']); STATS['rootdepth'][dd] = STATS['rootdepth'].get(dd, 0) + 1
        STATS['XeqXp'] = STATS.get('XeqXp', 0) + (XX == XXp)
        STATS.setdefault('items', {}); ri = len(root['world'][0]); STATS['items'][ri] = STATS['items'].get(ri, 0) + 1
        try:
            if os.environ.get('NEG') == 'nonuniv':
                # remove b-edges to vertices that are not neighbours of b on X or X' (b no longer universal)
                keep = {XX[-2], XXp[-2]}
                for x in range(n - 1):
                    if x not in keep and rng.random() < 0.5: adj[x] &= ~(1 << b); adj[b] &= ~(1 << x)
            replay(root['cert'], assign, XX, XXp, adj, n, b)
            outcome['ok'] = outcome.get('ok', 0) + 1
        except AssertionError as ex:
            outcome['FAIL'] = outcome.get('FAIL', 0) + 1
            STATS.setdefault('failmsg', {}); fm = str(ex)[:40]; STATS['failmsg'][fm] = STATS['failmsg'].get(fm, 0) + 1
            if not os.environ.get('NEG'): print('FAIL n=%d' % n, ex, 'cfg', (m, j, c1, c2), 'P', P, flush=True)
        done += 1
        if done % 200 == 0: print('progress', done, outcome, STATS, flush=True)
    print('replay outcomes', outcome, STATS)
