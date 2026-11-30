"""Quick check of the S-deletion lemma: deleting any S-vertex s (bridging s-1,s+1) keeps a bad configuration bad
(as long as both colours survive).  Bad configurations sampled by z3 with no degree condition (S-S chords allowed)."""
import sys, z3, random
sys.path.insert(0, '.')
from model import Model
from check import is_bad
random.seed(5); tested = 0; fails = 0
for N in range(7, 13):
    M = Model(N, ss_chords=True); M.runs_and_nontrivial(sym=False); M.joins('J')
    M.sol.add(z3.PbGe([(z3.And(M.s[i], M.A[i]), 1) for i in range(N)], 2))
    M.sol.add(z3.PbGe([(z3.And(M.s[i], z3.Not(M.A[i])), 1) for i in range(N)], 2))
    # random extra structure to diversify: require some random chords
    for it in range(60):
        M.sol.push()
        for (a, b), v in random.sample(list(M.E.items()), min(len(M.E), 3)):
                M.sol.add(v if random.random() < 0.5 else z3.Not(v))
        for i in random.sample(range(N), 2):
            M.sol.add(M.s[i] if random.random() < 0.6 else z3.Not(M.s[i]))
        if M.sol.check() == z3.sat:
            lab, nb = M.decode(M.sol.model())
            nbs = {i: set(nb[i]) | {(i-1) % N, (i+1) % N} for i in range(N)}
            assert is_bad(lab, {i: sorted(v) for i, v in nbs.items()})
            for s in range(N):
                if lab[s] == 'T': continue
                rest = [i for i in range(N) if i != s]
                lab2 = ''.join(lab[i] for i in rest)
                if 'A' not in lab2 or 'B' not in lab2: continue
                idx = {v: k for k, v in enumerate(rest)}
                nb2 = {k: set() for k in range(N - 1)}
                for v in rest:
                    for w in nbs[v]:
                        if w != s: nb2[idx[v]].add(idx[w])
                p, q = idx[(s - 1) % N], idx[(s + 1) % N]
                nb2[p].add(q); nb2[q].add(p)
                tested += 1
                if not is_bad(lab2, {k: sorted(v) for k, v in nb2.items()}):
                    fails += 1; print('FAIL', lab, s)
        M.sol.pop()
print('S-deletions tested', tested, 'failures', fails)
