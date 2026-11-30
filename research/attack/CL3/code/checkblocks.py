"""For a configuration (adj file) and label string: for every transition block W = [x+1, y-1], report which
of: B-join at a, B-join at c, Lemma J (x,y), MJ 2-piece split j, holds; also the counts in the proof."""
import sys
L_ = open(sys.argv[1]).read().split(); n = int(L_[0]); M = L_[1:1 + n]; lab = sys.argv[2]
adj = [[M[i][j] == '1' for j in range(n)] for i in range(n)]
N = n - 1; S = [lab[i] != 'T' for i in range(N)]
for x in range(N):
    if not S[x] or S[(x + 1) % N]: continue
    y = (x + 1) % N
    while not S[y]: y = (y + 1) % N
    if lab[x] == lab[y]: continue
    W = [(x + 1 + i) % N for i in range(((y - x - 1) % N))]
    m = len(W); Lp = N - m
    P = [(y + i) % N for i in range(Lp)]
    a, c = W[0], W[-1]
    Sa = {u for u in range(Lp - 1) if adj[a][P[u + 1]]}; Sc = {u for u in range(Lp - 1) if adj[c][P[u]]}
    J = bool(Sa & Sc)
    Xb = 'B' if lab[x] == 'A' else 'A'; Xa = lab[x]
    bja = any(adj[a][(v + 1) % N] for v in range(N) if lab[v] == lab[y] and v != x)
    bjc = any(adj[c][(v - 1) % N] for v in range(N) if lab[v] == lab[x] and v != y)
    splits = []
    for j in range(1, m):
        tj, tj1 = W[j - 1], W[j]
        Pj = any(adj[tj][P[u]] for u in Sa); Qj1 = any(adj[tj1][P[u + 1]] for u in Sc)
        if Pj and Qj1: splits.append(j)
    caps = [v for v in range(1, Lp - 1) if v in Sa and (v - 1) in Sc]
    TinP = [v for v in range(Lp) if not S[P[v]]]
    print('block', W, lab[x] + '->' + lab[y], 'J', J, 'Bjoin_a', bja, 'Bjoin_c', bjc, 'MJ2 splits', splits,
          '|T∩P|', len(TinP), '#ca', len(caps), 'eta', len(TinP) - len(caps))
