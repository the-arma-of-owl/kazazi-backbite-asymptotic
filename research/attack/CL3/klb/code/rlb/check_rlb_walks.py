import random, sys
sys.path.insert(0, '..'); sys.path.insert(0, '../explore')
from collections import Counter
from check_rlb import check_instance, walks_check
from gen2opt import make
rng = random.Random(int(sys.argv[2])); stats = Counter()
for t in range(int(sys.argv[1])):
    n = rng.choice([9, 10, 11, 12, 13, 14]); k = rng.randint(3, n - 4); p = n - 1 - k
    if p < 2: continue
    adj = make(n, p, k, rng, rng.choice([0.0, 0.1, 0.2]), force_bad=False)
    if adj is None: continue
    stats['instances'] += 1
    check_instance(adj, n, p, k, stats); walks_check(adj, n, p, k, stats)
print(dict(stats))
