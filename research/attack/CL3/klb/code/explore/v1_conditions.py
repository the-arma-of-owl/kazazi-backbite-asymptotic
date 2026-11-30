"""Type v1: which finishing conditions hold at some A-rotation front?  X=(A,B,v,b)."""
import random, sys
from collections import deque, Counter
from typev import make_v
def analyze(adj, n, p, k):
    b = n-1; A = list(range(p)); M = list(range(p, p+k)); v = p+k; w = p-1
    S = adj[b]
    seen = {tuple(A)}; dq = deque([tuple(A)]); R = []
    while dq:
        Aa = dq.popleft(); R.append(Aa); f = Aa[0]
        for j in range(2, len(Aa)):
            if Aa[j] in adj[f]:
                A2 = Aa[:j][::-1] + Aa[j:]
                if A2 not in seen: seen.add(A2); dq.append(A2)
    conds = Counter()
    def m(i): return M[i-1]
    for Aa in R:
        f = Aa[0]
        c = set()
        if v in adj[f]: c.add('F1')
        I = [i for i in range(2, k) if m(i) in adj[f]]
        if any(m(j+1) in adj[m(i-1)] for i in I for j in I if j >= i): c.add('F2')
        if f in S:
            if w in adj[v]: c.add('F3')
            if any(m(i) in adj[v] and m(i+1) in adj[v] for i in range(1, k)): c.add('F5')
            if any(Aa[i] in adj[v] and Aa[i+1] in adj[v] for i in range(p-1)): c.add('F6')
            c.add('S')
        for x in c: conds[x] += 1
    return conds, len(R)
if __name__ == '__main__':
    n, p, k, trials, seed, adv = map(int, sys.argv[1:7])
    rng = random.Random(seed); tot = Counter(); none = 0; cnt = 0
    for t in range(trials):
        adj = make_v(n, p, k, rng, 0.1, adv=bool(adv))
        if adj is None: continue
        cnt += 1
        conds, nr = analyze(adj, n, p, k)
        good = any(x in conds for x in ('F1', 'F2', 'F3', 'F5', 'F6'))
        if not good: none += 1
        for x in conds: tot[x] += 1
    print('instances', cnt, 'with none of F1,F2,F3,F5,F6 at any front:', none, dict(tot))
