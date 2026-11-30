"""Random structured patterns, CEGAR with Lemma J + MJ.  hyp: star | hd.  Regions: 2r alternating classes,
each region a sequence of runs split by non-transition T-blocks with prob q; transition blocks length in [mmin,mmax].
Usage: scan_mj.py N r mmin mmax q count seed hyp"""
import sys, random, time, z3
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
from mjlib import cross_mj
def cegar(pat, hyp, maxiter=5000):
    N = len(pat); S = [c != 'T' for c in pat]; h = (N + 2) // 2; tau = N - sum(S)
    E = {}
    def adj(p, q):
        p %= N; q %= N
        if p == q: return z3.BoolVal(False)
        if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
        a, b = min(p, q), max(p, q)
        if S[a] and S[b]: return z3.BoolVal(False)
        if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
        return E[(a, b)]
    sol = z3.Solver(); sol.set('timeout', 600000)
    add_bad_constraints(sol, pat, adj, 'J')
    need = tau + 1 if hyp == 'star' else h
    for t in range(N):
        if not S[t]: sol.add(z3.PbGe([(adj(t, j), 1) for j in range(N) if j != t], need))
    for it in range(maxiter):
        r = sol.check()
        if r != z3.sat: return ('unsat' if r == z3.unsat else 'unknown'), it
        m = sol.model()
        Aj = [[(i != j and z3.is_true(m.eval(adj(i, j)))) for j in range(N)] for i in range(N)]
        cj = cross_mj(N, lambda p, q: Aj[p % N][q % N], pat)
        if not cj: return 'BAD', it
        x, y, cert = cj[0]
        sol.add(z3.Not(z3.And([adj(q, u) for (p, q, u) in cert] + [adj(p, u + 1) for (p, q, u) in cert])))
    return 'maxiter', maxiter
if __name__ == '__main__':
    N = int(sys.argv[1]); r = int(sys.argv[2]); mmin = int(sys.argv[3]); mmax = int(sys.argv[4]); q = float(sys.argv[5])
    count = int(sys.argv[6]); random.seed(int(sys.argv[7])); hyp = sys.argv[8]
    h = (N + 2) // 2; done = 0; seen = set(); t0 = time.time(); tries = 0; stats = {}
    while done < count and tries < 200000:
        tries += 1
        ms = [random.randint(mmin, mmax) for _ in range(2 * r)]
        rest = N - sum(ms)
        if rest < 2 * r: continue
        cuts = sorted(random.sample(range(1, rest), 2 * r - 1))
        sizes = [b - a for a, b in zip([0] + cuts, cuts + [rest])]
        pat = ''
        for i in range(2 * r):
            cl = 'A' if i % 2 == 0 else 'B'; reg = ''
            for k in range(sizes[i]):
                if 0 < k < sizes[i] - 1 and random.random() < q and reg[-1] != 'T': reg += 'T'
                else: reg += cl
            pat += reg + 'T' * ms[i]
        nS = sum(c != 'T' for c in pat); tau = N - nS
        if hyp == 'hd' and nS < h: continue
        if hyp == 'star' and tau + 1 > N - 1: continue
        key = min(pat[k:] + pat[:k] for k in range(N))
        if key in seen: continue
        seen.add(key); done += 1
        res, it = cegar(pat, hyp)
        stats[res] = stats.get(res, 0) + 1
        if res != 'unsat': print(res, it, pat, flush=True)
    print('done N', N, 'r', r, 'm', mmin, mmax, 'q', q, hyp, 'patterns', done, stats, '%.0fs' % (time.time() - t0), flush=True)
