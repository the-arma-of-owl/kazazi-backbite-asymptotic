"""Random structured patterns under FULL Dirac (and optionally HD), Lemma J family.
Regions: 2r alternating classes; each region = sequence of runs separated by non-transition T-blocks (prob q);
transition blocks of random length in [mmin, mmax].  Usage: randfull.py N r mmin mmax q count seed [mode]"""
import sys, random, time, z3
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from scanfull import test
N = int(sys.argv[1]); r = int(sys.argv[2]); mmin = int(sys.argv[3]); mmax = int(sys.argv[4]); q = float(sys.argv[5])
count = int(sys.argv[6]); seed = int(sys.argv[7]); mode = sys.argv[8] if len(sys.argv) > 8 else 'full'
random.seed(seed); h = (N + 2) // 2
done = 0; t0 = time.time(); seen = set()
while done < count:
    ms = [random.randint(mmin, mmax) for _ in range(2 * r)]
    tau_tr = sum(ms)
    rest = N - tau_tr
    if rest < 2 * r: continue
    # distribute rest among 2r regions (each >= 1)
    cuts = sorted(random.sample(range(1, rest), 2 * r - 1)) if rest > 2 * r - 1 else list(range(1, 2 * r))
    sizes = [b - a for a, b in zip([0] + cuts, cuts + [rest])]
    if min(sizes) < 1: continue
    pat = ''
    for i in range(2 * r):
        cl = 'A' if i % 2 == 0 else 'B'
        reg = ''
        for k in range(sizes[i]):
            if 0 < k < sizes[i] - 1 and random.random() < q and reg[-1] != 'T': reg += 'T'
            else: reg += cl
        pat += reg + 'T' * ms[i]
    S = sum(c != 'T' for c in pat)
    if S < h: continue
    key = min(pat[k:] + pat[:k] for k in range(N))
    if key in seen: continue
    seen.add(key); done += 1
    res = test(pat, mode, tmo=300000)
    if res != z3.unsat: print(res, pat, flush=True)
print('done N', N, 'r', r, 'm in [%d,%d]' % (mmin, mmax), 'q', q, mode, 'patterns', done, '%.0fs' % (time.time() - t0), flush=True)
