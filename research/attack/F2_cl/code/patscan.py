"""Scan structured labelled patterns for bad configurations (no H-edge across the A/B split).
Pattern family: 2r alternating regions (sizes s_1..s_2r, each a single run) separated by transition blocks of
lengths m_1..m_2r.  Optional extra: regions may be split by non-transition blocks (opt 'split').
Hypothesis: 'star' (d(t) >= tau+1) or 'dirac' (d(t) >= ceil((N+1)/2), |S| >= ceil((N+1)/2)), or 'half' (d >= N/2).
Join family: J (Lemma J), or J+X with extra families (see joins.py).
Usage: patscan.py hyp N r [fam] [maxpat] [timeout_ms]"""
import sys, z3, itertools, time, random
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints

def compositions(total, parts, minv):
    if parts == 1:
        if total >= minv: yield (total,)
        return
    for v in range(minv, total - minv * (parts - 1) + 1):
        for rest in compositions(total - v, parts - 1, minv):
            yield (v,) + rest

def canon(pat):
    N = len(pat); best = None
    for r in range(N):
        q = pat[r:] + pat[:r]
        for qq in (q, q.translate(str.maketrans('AB', 'BA')), q[::-1], q[::-1].translate(str.maketrans('AB', 'BA'))):
            if best is None or qq < best: best = qq
    return best

def test_pattern(pat, hyp, fam, tmo):
    N = len(pat); S = [c != 'T' for c in pat]; tau = N - sum(S)
    E = {}
    def adj(p, q):
        p %= N; q %= N
        if p == q: return z3.BoolVal(False)
        if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
        a, b = min(p, q), max(p, q)
        if S[a] and S[b]: return z3.BoolVal(False)
        if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
        return E[(a, b)]
    sol = z3.Solver(); sol.set('timeout', tmo)
    if hyp == 'star': need = tau + 1
    elif hyp == 'dirac': need = (N + 2) // 2
    elif hyp == 'half': need = (N + 1) // 2
    elif hyp.startswith('k'): need = tau + 1 + int(hyp[1:])
    for i in range(N):
        if not S[i]:
            sol.add(z3.PbGe([(adj(i, j), 1) for j in range(N) if j != i], need))
    add_bad_constraints(sol, pat, adj, fam)
    r = sol.check()
    res = None
    if r == z3.sat:
        m = sol.model()
        res = {i: [j for j in range(N) if j != i and z3.is_true(m.eval(adj(i, j)))] for i in range(N)}
    return r, res

if __name__ == '__main__':
    hyp = sys.argv[1]; N = int(sys.argv[2]); r = int(sys.argv[3])
    fam = sys.argv[4] if len(sys.argv) > 4 else 'J'
    maxpat = int(sys.argv[5]) if len(sys.argv) > 5 else 10**9
    tmo = int(sys.argv[6]) if len(sys.argv) > 6 else 60000
    seen = set(); cnt = 0; nsat = 0; nunk = 0
    t0 = time.time()
    for tau in range(2 * r, N):
        nS = N - tau
        if hyp == 'dirac' and nS < (N + 2) // 2: continue
        if hyp == 'star' and False: pass
        need = {'star': tau + 1, 'dirac': (N + 2) // 2, 'half': (N + 1) // 2}.get(hyp, tau + 1 + (int(hyp[1:]) if hyp[0] == 'k' else 0))
        if need > N - 1: continue
        for ms in compositions(tau, 2 * r, 2 if hyp != 'any1' else 1):
            for ss in compositions(nS, 2 * r, 1):
                pat = ''
                for i in range(2 * r):
                    pat += ('A' if i % 2 == 0 else 'B') * ss[i] + 'T' * ms[i]
                c = canon(pat)
                if c in seen: continue
                seen.add(c); cnt += 1
                if cnt > maxpat: break
                res, cfg = test_pattern(pat, hyp, fam, tmo)
                if res == z3.sat:
                    nsat += 1
                    print('SAT', pat, 'tau', tau, flush=True)
                    if nsat <= 3:
                        for i in range(N):
                            if pat[i] == 'T':
                                print('   T%2d %s' % (i, ''.join(pat[j] if j in cfg[i] else '.' for j in range(N))))
                elif res != z3.unsat:
                    nunk += 1; print('UNKNOWN', pat, flush=True)
    print('done hyp', hyp, 'N', N, 'r', r, 'fam', fam, 'patterns', cnt, 'sat', nsat, 'unknown', nunk, 'time %.1f' % (time.time() - t0), flush=True)
