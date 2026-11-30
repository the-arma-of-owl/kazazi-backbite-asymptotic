import random, sys
from gen2opt_adv import make_adv
from gen2opt import rbwalk
n, p, k, trials, seed = map(int, sys.argv[1:6]); extra = float(sys.argv[6]); cap = int(sys.argv[7])
rng = random.Random(seed)
res = {}
for t in range(trials):
    adj = make_adv(n, p, k, rng, extra)
    if adj is None: continue
    Z = list(range(p)) + list(range(p, p+k)) + [n-1]
    Zp = list(range(p)) + list(range(p+k-1, p-1, -1)) + [n-1]
    out = rbwalk(adj, n, Z, Zp, cap)
    first = out.split('\n')[0]
    key = first.split()[0] + (' ' + first.split()[1] if first.startswith('dist') else '')
    res[key] = res.get(key, 0) + 1
    if first.startswith('unreach'):
        print('UNREACHABLE', t, first); 
        for v in range(n): print('  ', v, sorted(adj[v]))
    sys.stdout.flush()
print(res)
