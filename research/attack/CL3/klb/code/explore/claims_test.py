"""Empirical test of reduction claims for type-b 2-opt (F, M, b):
 base: some F-rotation front in N(b)|N(m1)|N(mk)
 ins : some F-rotation front adjacent to two consecutive M vertices
 ext : some F-rotation front f* with i<=j interior, f*~m_i, f*~m_j, m_{i-1}~m_{j+1}"""
import random, sys
from collections import deque, Counter
from gen2opt_adv import make_adv
from gen2opt import make
def fronts(adj, F):
    seen = {F}; dq = deque([F]); out = set()
    while dq:
        P = dq.popleft(); out.add(P[0]); f = P[0]
        for j in range(2, len(P)):
            if P[j] in adj[f]:
                Q = P[:j][::-1] + P[j:]
                if Q not in seen: seen.add(Q); dq.append(Q)
    return out
def classify(adj, n, p, k):
    b = n-1; M = list(range(p, p+k)); m1, mk = M[0], M[-1]
    fr = fronts(adj, tuple(range(p)))
    base = any(f in adj[b] or f in adj[m1] or f in adj[mk] for f in fr)
    ins = any(M[i] in adj[f] and M[i+1] in adj[f] for f in fr for i in range(k-1))
    ins0 = any(M[i] in adj[0] and M[i+1] in adj[0] for i in range(k-1))
    ext = False
    for f in fr:
        A = [i for i in range(1, k-1) if M[i] in adj[f]]
        if any(M[j+1] in adj[M[i-1]] for i in A for j in A if j >= i): ext = True; break
    return base, ins, ins0, ext
if __name__ == '__main__':
    n, p, k, trials, seed = map(int, sys.argv[1:6]); adv = int(sys.argv[6])
    rng = random.Random(seed); C = Counter()
    for t in range(trials):
        adj = make_adv(n, p, k, rng, 0.1) if adv else make(n, p, k, rng, 0.05)
        if adj is None: continue
        base, ins, ins0, ext = classify(adj, n, p, k)
        C[('base' if base else '') + ('+ins' if ins else '') + ('(ins0)' if ins0 else '') + ('+ext' if ext else '')] += 1
    print(C)
