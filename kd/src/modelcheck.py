"""modelcheck.py -- independent end-to-end test of the KL reduction (anchored version of Estereg's T3/T4):
for concrete Dirac graphs F, non-edges uv, paths P in P_e ending at b, front moves P->P' keeping e and
anchored exits X of P, X' of P': find a generated world (from klgen.all_kl_worlds) of which (F,X,X') is a
model, by brute-force matching (items -> vertex runs), NOT by rebuilding the world from the configuration."""
import sys, random, itertools
import anch
from klgen import all_kl_worlds

def matches(W, adj, X, Xp):
    """is (F,X,X') a model of W?  brute force over compositions of X into items."""
    n = len(X); r = W.r
    kinds = W.kinds
    # choose lengths: points 1, segments >= 1, total n
    segs = [i for i in range(r) if kinds[i] == 'S']
    rest = n - (r - len(segs)) - len(segs)   # extra vertices to distribute over segments
    if rest < 0: return False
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
        for i in range(r): runs.append(X[pos:pos+lens[i]]); pos += lens[i]
        seq = []
        for s in W.xp:
            i = s if s >= 0 else ~s
            seq += runs[i] if s >= 0 else runs[i][::-1]
        if seq != Xp: continue
        ok = True
        for a, b in W.E:
            if runs[b][0] not in adj[runs[a][0]]: ok = False; break
        if not ok: continue
        for a, b in W.N:
            if runs[b][0] in adj[runs[a][0]]: ok = False; break
        if ok: return True
    return False

def ham_paths_ending(adj, n, b):
    out = []
    def dfs(path, used):
        if len(path) == n: out.append(path[::-1]); return
        for w in adj[path[-1]]:
            if not used >> w & 1: dfs(path + [w], used | 1 << w)
    dfs([b], 1 << b)
    return out

def exits(F, P, m):
    n = len(P); x, y = P[m-1], P[m]; out = []
    for c in range(0, n):
        if c == m: continue
        if c < m:
            if P[c] not in F[y]: continue
            if c >= 1 and P[c-1] not in F[x]: continue
            out.append(P[:c] + P[c:m][::-1] + P[m:])
        else:
            if P[c-1] not in F[x]: continue
            if P[c] not in F[y]: continue
            out.append(P[:m] + P[m:c][::-1] + P[c:])
    return out

if __name__ == '__main__':
    import gengraphs
    nmin, nmax, ngraphs, samples, seed = map(int, sys.argv[1:6])
    worlds = [w for w, cfg in all_kl_worlds(14).values()]
    byr = {}
    for W in worlds: byr.setdefault(W.r, []).append(W)
    rng = random.Random(seed); tested = 0; missing = 0
    for n in range(nmin, nmax + 1):
        for g in range(ngraphs):
            F = gengraphs.random_min_dirac(n, rng)
            if rng.random() < 0.5:   # add some random extra edges
                for a in range(n):
                    for b in range(a+1, n):
                        if rng.random() < 0.15: F[a].add(b); F[b].add(a)
            non = [(a, b) for a in range(n) for b in range(a+1, n) if b not in F[a]]
            if not non: continue
            for t in range(samples):
                u, v = rng.choice(non); bb = rng.randrange(n)
                J = [set(s) for s in F]; J[u].add(v); J[v].add(u)
                Ps = [P for P in ham_paths_ending(J, n, bb) if any({P[i], P[i+1]} == {u, v} for i in range(n-1))]
                if not Ps: continue
                P = rng.choice(Ps)
                m = [i+1 for i in range(n-1) if {P[i], P[i+1]} == {u, v}][0]
                EX = exits(F, P, m)
                assert EX, 'no anchored exit!'
                js = [j for j in range(2, n+1) if j != m+1 and P[j-1] in F[P[0]]]
                j = rng.choice(js)
                Pp = P[:j-1][::-1] + P[j-1:]
                mp = [i+1 for i in range(n-1) if {Pp[i], Pp[i+1]} == {u, v}][0]
                EX2 = exits(F, Pp, mp)
                X = rng.choice(EX); Xp = rng.choice(EX2)
                found = any(matches(W, F, X, Xp) or matches(W, F, Xp, X) for rr in byr for W in byr[rr])
                tested += 1
                if not found:
                    missing += 1; print('NOT COVERED', n, P, m, j, X, Xp, flush=True)
    print('tested', tested, 'not covered', missing)
