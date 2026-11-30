"""Random patterns with all S-runs of length <= 2, >= 4 transitions, no singleton transition block; test (HD) and
full Dirac.  Usage: shortruns.py N count seed mode"""
import sys, random, time, z3
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from scanfull import test
N = int(sys.argv[1]); count = int(sys.argv[2]); random.seed(int(sys.argv[3])); mode = sys.argv[4]
h = (N + 2) // 2; done = 0; seen = set(); t0 = time.time(); tries = 0
while done < count and tries < 10**6:
    tries += 1
    # build: choose number of runs k, run lengths in {1,2}, block lengths >= 1, classes per run
    k = random.randint(4, N // 2)
    runs = [random.choice([1, 2]) for _ in range(k)]
    sS = sum(runs)
    if sS < h: continue
    tau = N - sS
    if tau < k: continue
    # distribute tau into k blocks each >= 1
    cuts = sorted(random.sample(range(1, tau), k - 1)) if tau > k - 1 and k > 1 else []
    if len(cuts) != k - 1: continue
    blocks = [b - a for a, b in zip([0] + cuts, cuts + [tau])]
    # classes: choose transitions positions: random classes per run, require >= 4 transitions
    cls = [random.choice('AB') for _ in range(k)]
    trans = [i for i in range(k) if cls[i] != cls[(i + 1) % k]]
    if len(trans) < 4: continue
    if any(blocks[i] == 1 for i in trans): continue   # block i lies between run i and run i+1
    pat = ''.join(cls[i] * runs[i] + 'T' * blocks[i] for i in range(k))
    key = min(min(pat[j:] + pat[:j], (pat[j:] + pat[:j]).translate(str.maketrans('AB', 'BA'))) for j in range(N))
    if key in seen: continue
    seen.add(key); done += 1
    res = test(pat, mode, tmo=300000)
    if res != z3.unsat: print(res, pat, flush=True)
print('done N', N, mode, 'patterns', done, '%.0fs' % (time.time() - t0), flush=True)
