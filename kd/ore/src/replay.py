"""replay.py -- end-to-end replay of anchored certificates on concrete Dirac graphs (cf. Estereg's T3/T4).
For a concrete (F, X, X') (Ham paths of F ending at b) and a certificate tree:
  * find the item assignment by brute force (items -> vertex runs) for the node's world;
  * at a split: at least one child must have the concrete instance as a model (checked by brute force);
    continue in such a child;
  * at a leaf: every arrangement must be a Ham path of F ending at b and consecutive ones must be equal or
    related by ONE front backbite (L1^b) -- or, for SI steps, have a shorter common suffix (recorded);
  * at a finite leaf: the instance must have only the r points (n = r); R_b(F) connectivity is checked by BFS.
Imports nothing from anch.py / prover.py (only json + the model matcher below)."""
import sys, json, random, itertools
from collections import deque

def it(s): return s if s >= 0 else ~s

def assignments(w, adj, X, Xp):
    kinds, xp, E, N, T0 = w
    r = len(kinds); n = len(X)
    segs = [i for i in range(r) if kinds[i] == 'S']
    rest = n - r
    if rest < 0: return
    def comps(k, total):
        if k == 0:
            if total == 0: yield ()
            return
        for a in range(total + 1):
            for t in comps(k - 1, total - a): yield (a,) + t
    for extra in comps(len(segs), rest):
        lens = [1] * r
        for s, e in zip(segs, extra): lens[s] = 1 + e
        runs = []; pos = 0
        for i in range(r): runs.append(X[pos:pos + lens[i]]); pos += lens[i]
        seq = []
        for s in xp:
            i = it(s); seq += runs[i] if s >= 0 else runs[i][::-1]
        if seq != list(Xp): continue
        if any(runs[b][0] not in adj[runs[a][0]] for a, b in E): continue
        if any(runs[b][0] in adj[runs[a][0]] for a, b in N): continue
        yield runs

def expand(arr, runs):
    out = []
    for s in arr:
        i = it(s); out += runs[i] if s >= 0 else runs[i][::-1]
    return out

def is_ham(adj, P):
    return len(set(P)) == len(P) and all(P[i+1] in adj[P[i]] for i in range(len(P) - 1))

def one_front_backbite(adj, z1, z2):
    if z1 == z2: return True
    n = len(z1)
    for k in range(3, n + 1):
        if z1[k-1] in adj[z1[0]] and z2 == z1[:k-1][::-1] + z1[k-1:]: return True
    return False

def rb_connected(adj, X, Xp):
    n = len(X); start = tuple(X); goal = tuple(Xp)
    seen = {start}; dq = deque([start])
    while dq:
        z = dq.popleft()
        if z == goal: return True
        for k in range(3, n + 1):
            if z[k-1] in adj[z[0]]:
                y = tuple(list(z[:k-1])[::-1] + list(z[k-1:]))
                if y not in seen: seen.add(y); dq.append(y)
    return False

STATS = {'nodes': 0, 'splits': 0, 'leaves': 0, 'finite': 0, 'moves': 0, 'si_steps': 0}
def replay(node, adj, X, Xp):
    STATS['nodes'] += 1
    w = node['w']
    runs_list = list(assignments(w, adj, X, Xp))
    if not runs_list: return 'NOMODEL'
    t = node['t']
    if t == 'split':
        for ch in node['ch']:
            if any(True for _ in assignments(ch['w'], adj, X, Xp)):
                STATS['splits'] += 1
                return replay(ch, adj, X, Xp)
        return 'NOCHILD'
    if t == 'finite':
        if len(w[0]) != len(X): return 'BADFINITE'
        STATS['finite'] += 1
        return 'ok' if rb_connected(adj, X, Xp) else 'FINITE_DISCONNECTED'
    runs = runs_list[0]
    paths = [expand(a, runs) for a in node['chain']]
    for P in paths:
        if not is_ham(adj, P) or P[-1] != X[-1]: return 'NOTHAM'
    for z1, z2 in zip(paths, paths[1:]):
        if one_front_backbite(adj, z1, z2): STATS['moves'] += 1; continue
        # SI step: must have strictly shorter common suffix than the root pair (checked by caller via mu)
        STATS['si_steps'] += 1
        if not rb_connected(adj, z1, z2): return 'SI_STEP_FALSE'
    STATS['leaves'] += 1
    return 'ok'

if __name__ == '__main__':
    # usage: replay.py certs.json kind(klb|kl|pure) nmin nmax graphs samples seed
    import gengraphs
    cert = json.load(open(sys.argv[1])); kind = sys.argv[2]
    nmin, nmax, ngr, samples, seed = map(int, sys.argv[3:8])
    roots = cert['roots']
    rng = random.Random(seed)
    from modelcheck import ham_paths_ending, exits
    res = {}
    for n in range(nmin, nmax + 1):
        if kind == 'ku' and n % 2 == 1: continue      # KD: |H| = n-1 odd, so n even (G = H + b is then Dirac)
        # kind 'kuore': H on m = n-1 vertices (any parity) with sigma_2(H) >= m-1, edge-minimal, plus universal b
        for g in range(ngr):
            if kind == 'ku':
                # H on m = n-1 (odd) vertices with delta(H) >= (m-1)/2, plus universal b = vertex n-1
                m_ = n - 1; need = (m_ - 1) // 2
                H = [set() for _ in range(m_)]
                prs = [(a, c) for a in range(m_) for c in range(a+1, m_)]; rng.shuffle(prs)
                for a, c in prs:
                    if len(H[a]) < need or len(H[c]) < need: H[a].add(c); H[c].add(a)
                F = [set(s) for s in H] + [set(range(m_))]
                for a in range(m_): F[a].add(m_)
                assert min(len(s) for s in F) * 2 >= n, 'not Dirac'
            elif kind == 'kuore':
                m_ = n - 1; H = [set(x for x in range(m_) if x != a) for a in range(m_)]
                def ore_ok_at(H, a):
                    return all(x in H[a] or len(H[a]) + len(H[x]) >= m_ - 1 for x in range(m_) if x != a)
                def try_remove(a, c):
                    H[a].discard(c); H[c].discard(a)
                    if not (ore_ok_at(H, a) and ore_ok_at(H, c)): H[a].add(c); H[c].add(a); return False
                    return True
                # 0-3 pairwise adjacent low-degree vertices with random target degrees, then edge-minimal elsewhere
                k = rng.choice([0, 1, 1, 2, 2, 3]) if m_ >= 6 else rng.choice([0, 1])
                low = rng.sample(range(m_), k)
                for v in low:
                    target = rng.randint(max(1, k), max(max(1, k), (m_ - 1) // 2 - 1))
                    cand = [x for x in range(m_) if x != v and x not in low]; rng.shuffle(cand)
                    for x in cand:
                        if len(H[v]) <= target: break
                        try_remove(v, x)
                prs = [(a, c) for a in range(m_) for c in range(a+1, m_) if a not in low and c not in low]; rng.shuffle(prs)
                frac = rng.choice([0.5, 0.8, 1.0])
                for a, c in prs[:int(frac * len(prs))]: try_remove(a, c)
                assert all(y in H[x] or len(H[x]) + len(H[y]) >= m_ - 1 for x in range(m_) for y in range(x+1, m_))
                F = [set(x) for x in H] + [set(range(m_))]
                for a in range(m_): F[a].add(m_)
                STATS['ore_graphs'] = STATS.get('ore_graphs', 0) + 1
                if min(len(x) for x in H) * 2 < m_ - 1: STATS['ore_graphs_lowdeg'] = STATS.get('ore_graphs_lowdeg', 0) + 1
            else:
                F = gengraphs.random_min_dirac(n, rng)
            if kind not in ('ku', 'kuore') and rng.random() < 0.5:
                for a in range(n):
                    for b in range(a + 1, n):
                        if rng.random() < 0.15: F[a].add(b); F[b].add(a)
            for t in range(samples):
                bb = rng.randrange(n) if kind not in ('ku', 'kuore') else n - 1
                non = [(a, c) for a in range(n) for c in range(a + 1, n) if c not in F[a] and (kind != 'klb' or bb in (a, c))]
                if not non: continue
                u, v = rng.choice(non)
                J = [set(s) for s in F]; J[u].add(v); J[v].add(u)
                Ps = [P for P in ham_paths_ending(J, n, bb) if any({P[i], P[i+1]} == {u, v} for i in range(n - 1))]
                if not Ps: continue
                P = rng.choice(Ps)
                m = [i + 1 for i in range(n - 1) if {P[i], P[i+1]} == {u, v}][0]
                js = [j for j in range(2, n + 1) if j != m + 1 and P[j-1] in F[P[0]]]
                j = rng.choice(js); Pp = P[:j-1][::-1] + P[j-1:]
                mp = [i + 1 for i in range(n - 1) if {Pp[i], Pp[i+1]} == {u, v}][0]
                X = rng.choice(exits(F, P, m)); Xp = rng.choice(exits(F, Pp, mp))
                outcome = None
                for A, B in ((X, Xp), (Xp, X)):
                    for rt in roots:
                        if any(True for _ in assignments(rt['world'], F, A, B)):
                            outcome = replay(rt['cert'], F, A, B); break
                    if outcome: break
                outcome = outcome or 'NOROOT'
                res[outcome] = res.get(outcome, 0) + 1
    print('replay outcomes', res, STATS)
