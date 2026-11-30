"""For a configuration file (adj, b = n-1, C = 0..N-1) and its bad bipartition given as a label string,
compute for every transition block U and every t in U the cluster indices (order starting just after U):
 for A->B-type joins at internal edges of a B->A block U: alpha(t) = first A+ cluster containing an A+-nbr,
 beta(t) = last B- cluster containing a B- nbr; print the sequences."""
import sys
L = open(sys.argv[1]).read().split(); n = int(L[0]); M = L[1:1 + n]; lab = sys.argv[2]
adj = [[M[i][j] == '1' for j in range(n)] for i in range(n)]
N = n - 1
S = [lab[i] != 'T' for i in range(N)]
# blocks
blocks = []
i = 0
start = None
for st in range(N):
    if S[st] and not S[(st + 1) % N]: start = st; break
pos = start; seen = 0
while seen < N:
    if not S[(pos + 1) % N]:
        j = (pos + 1) % N; blk = []
        while not S[j]: blk.append(j); j = (j + 1) % N
        blocks.append((pos, blk, j)); seen += len(blk) + 1; pos = j
    else:
        pos = (pos + 1) % N; seen += 1
    if len(blocks) > N: break
Aplus = {(v + 1) % N for v in range(N) if lab[v] == 'A'}; Bminus = {(v - 1) % N for v in range(N) if lab[v] == 'B'}
Aminus = {(v - 1) % N for v in range(N) if lab[v] == 'A'}; Bplus = {(v + 1) % N for v in range(N) if lab[v] == 'B'}
for (x, blk, y) in blocks:
    if lab[x] == lab[y]: continue
    typ = lab[x] + '->' + lab[y]
    # order starting just after the block
    order = [(y + k) % N for k in range(N - len(blk))]
    rank = {v: k for k, v in enumerate(order)}
    if typ == 'B->A': P1, P2, nm = Aplus, Bminus, ('A+', 'B-')
    else: P1, P2, nm = Bplus, Aminus, ('B+', 'A-')
    out = []
    for t in blk:
        r1 = [rank[v] for v in range(N) if adj[t][v] and v in P1 and v in rank]
        r2 = [rank[v] for v in range(N) if adj[t][v] and v in P2 and v in rank]
        out.append((t, min(r1) if r1 else None, max(r2) if r2 else None))
    print(typ, 'block', blk, ' per t: (t, first %s-nbr rank, last %s-nbr rank)' % nm, out)
