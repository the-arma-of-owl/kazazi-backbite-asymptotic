"""Scan structured patterns under FULL Dirac (T >= h, S >= h-1 in G', S-S chords allowed) and also under (HD)
(T >= h, |S| >= h, no S-degree condition).  Patterns: 2r alternating single-run regions with sizes s_i and
transition blocks of sizes m_i.  Usage: scanfull.py N r mlist_csv [mode: full|hd] [maxpat]"""
import sys, z3, itertools, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
def test(pat, mode, tmo=120000):
    N = len(pat); S = [c != 'T' for c in pat]; h = (N + 2) // 2
    E = {}
    def adj(p, q):
        p %= N; q %= N
        if p == q: return z3.BoolVal(False)
        if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
        a, b = min(p, q), max(p, q)
        if mode == 'hd' and S[a] and S[b]: return z3.BoolVal(False)
        if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
        return E[(a, b)]
    sol = z3.Solver(); sol.set('timeout', tmo)
    add_bad_constraints(sol, pat, adj, 'J')
    for t in range(N):
        if not S[t]: sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], h))
        elif mode == 'full': sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], h - 1))
    return sol.check()
def comps(total, parts, minv):
    if parts == 1:
        if total >= minv: yield (total,)
        return
    for v in range(minv, total - minv * (parts - 1) + 1):
        for rest in comps(total - v, parts - 1, minv): yield (v,) + rest
if __name__ == '__main__':
    N = int(sys.argv[1]); r = int(sys.argv[2]); ms = tuple(int(v) for v in sys.argv[3].split(','))
    mode = sys.argv[4] if len(sys.argv) > 4 else 'full'; maxpat = int(sys.argv[5]) if len(sys.argv) > 5 else 10**9
    assert len(ms) == 2 * r
    tau = sum(ms); nS = N - tau; h = (N + 2) // 2
    if nS < h: print('|S| too small'); sys.exit()
    seen = set(); cnt = 0; t0 = time.time()
    for ss in comps(nS, 2 * r, 1):
        pat = ''.join(('A' if i % 2 == 0 else 'B') * ss[i] + 'T' * ms[i] for i in range(2 * r))
        key = min(pat[k:] + pat[:k] for k in range(N))
        if key in seen: continue
        seen.add(key); cnt += 1
        if cnt > maxpat: break
        res = test(pat, mode)
        if res != z3.unsat: print(res, pat, flush=True)
    print('done N', N, 'r', r, 'ms', ms, mode, 'patterns', min(cnt, maxpat), '%.1fs' % (time.time() - t0), flush=True)
