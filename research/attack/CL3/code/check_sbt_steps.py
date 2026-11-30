"""Validate the combinatorial steps (1)-(4) of the Shortest Block Theorem on random configurations WITHOUT any
degree hypothesis: for every transition block W with no B-join at its ends, no Lemma J for (x,y) and no 2-piece MJ
at W, check: (i) every ca-position is a T-vertex and no two are consecutive; (ii) some t in W has
Z_t ∩ (Σ_a ∪ (Σ_c+1)) = ∅; (iii) for that t, g_t <= 1 + z + #ca; (iv) z <= L+1-g_a-g_c.  Usage: N trials seed"""
import sys, random
N = int(sys.argv[1]); trials = int(sys.argv[2]); random.seed(int(sys.argv[3]))
prem = 0; viol = 0
for tr in range(trials):
    while True:
        lab = [random.choice('ABTT') for _ in range(N)]
        # make runs consistent: consecutive S same class
        for i in range(N):
            if lab[i] != 'T' and lab[(i - 1) % N] != 'T': lab[i] = lab[(i - 1) % N]
        if 'A' in lab and 'B' in lab and 'T' in lab and all(not (lab[i] != 'T' and lab[(i+1)%N] != 'T' and lab[i] != lab[(i+1)%N]) for i in range(N)): break
    p = random.uniform(0.1, 0.6)
    adj = [[False] * N for _ in range(N)]
    for i in range(N): adj[i][(i + 1) % N] = adj[(i + 1) % N][i] = True
    for i in range(N):
        for j in range(i + 2, N):
            if (j - i) % N != N - 1 and random.random() < p: adj[i][j] = adj[j][i] = True
    for x in range(N):
        if lab[x] == 'T' or lab[(x + 1) % N] != 'T': continue
        y = (x + 1) % N
        while lab[y] == 'T': y = (y + 1) % N
        if lab[x] == lab[y]: continue
        W = [(x + 1 + i) % N for i in range(((y - x - 1) % N))]; m = len(W); L = N - m
        P = [(y + i) % N for i in range(L)]; a, c = W[0], W[-1]
        X, Y = lab[x], lab[y]
        bja = any(adj[a][(v + 1) % N] for v in range(N) if lab[v] == Y)
        bjc = any(adj[c][(v - 1) % N] for v in range(N) if lab[v] == X)
        Sa = {u for u in range(L - 1) if adj[a][P[u + 1]]}; Sc = {u for u in range(L - 1) if adj[c][P[u]]}
        J = bool(Sa & Sc)
        Z = {t: {i for i in range(L) if adj[t][P[i]]} for t in W}
        mj = any(any(adj[W[j - 1]][P[u]] for u in Sa) and any(adj[W[j]][P[u + 1]] for u in Sc) for j in range(1, m))
        if bja or bjc or J or mj: continue
        prem += 1
        ca = [v for v in range(1, L - 1) if v in Sa and (v - 1) in Sc]
        ok_i = all(lab[P[v]] == 'T' for v in ca) and all((v + 1) not in ca for v in ca)
        Scp = {u + 1 for u in Sc}
        fail = [t for t in W if not (Z[t] & (Sa | Scp))]
        z = (L - 1) - len(Sa) - len(Sc)
        ok_ii = len(fail) > 0
        ok_iii = all(len(Z[t]) <= 1 + z + len(ca) for t in fail)
        ga, gc = len(Z[a]), len(Z[c])
        ok_iv = z <= L + 1 - ga - gc
        if not (ok_i and ok_ii and ok_iii and ok_iv):
            viol += 1; print('VIOLATION', ''.join(lab), W, ok_i, ok_ii, ok_iii, ok_iv); break
print('N', N, 'instances satisfying the premise (no join at W):', prem, 'violations:', viol)
